"""Structural checks for the constant-folding reconstruction Program."""


def assert_snapshot(snapshot):
    """Check identities and retained rows for the constant-folding fixture."""
    program = snapshot.program
    cost_sort = program.sorts[snapshot.options.cost_sort]
    assert cost_sort.WhichOneof("kind") == "primitive" and cost_sort.primitive.name == "i64"
    assert snapshot.options.seminaive

    # This fixture uses only scalar data and acyclic constructor expressions.
    # Either a scoped fresh or a grounded let can supply its class references.
    parents = {}
    locals_ = {}
    constructors = {declaration.name for declaration in program.constructors}
    rows = {}

    def canonical(value):
        while value in parents:
            value = parents[value]
        return value

    def constructor_row(name, args):
        for (callee, inputs), output in rows.items():
            if (name, args) == (callee, tuple(map(canonical, inputs))):
                return canonical(output)
        return None

    def value(index):
        node = program.nodes[index]
        match node.WhichOneof("kind"):
            case "var":
                return canonical(locals_[node.var])
            case "primitive_value":
                assert node.primitive_value.WhichOneof("value") == "i64"
                return node.primitive_value.i64
            case "call":
                assert node.call.func in constructors
                key = node.call.func, tuple(value(i) for i in node.call.args)
                output = constructor_row(*key)
                if output is None:
                    output = ("row", len(rows))
                    rows[key] = output
                return output
            case _:
                raise AssertionError("unexpected expression in constant-folding snapshot")

    assignments = {}
    sets = []
    subsumed = []
    additions = []
    for command in program.commands:
        match command.WhichOneof("kind"):
            case "add_rules":
                additions.append(command.add_rules)
            case "let":
                binding = program.nodes[command.let.binding]
                assert binding.WhichOneof("kind") == "binding"
                assert binding.binding not in assignments
                assignments[binding.binding] = value(command.let.value)
            case "action":
                action = command.action
                match action.WhichOneof("kind"):
                    case "fresh":
                        assert action.fresh.name not in locals_
                        assert program.sorts[action.fresh.sort_id].eq == "Math"
                        locals_[action.fresh.name] = ("fresh", action.fresh.name)
                    case "let":
                        assert action.let.name not in locals_
                        locals_[action.let.name] = value(action.let.value)
                    case "term":
                        value(action.term)
                    case "union":
                        left = value(action.union.lhs)
                        right = value(action.union.rhs)
                        assert isinstance(left, tuple) and isinstance(right, tuple)
                        if left != right:
                            parents[right] = left
                    case "set":
                        assert action.set.target.func == "value"
                        sets.append((tuple(value(i) for i in action.set.target.args), value(action.set.value)))
                    case "subsume":
                        assert action.subsume.func == "Add"
                        args = tuple(value(i) for i in action.subsume.args)
                        assert constructor_row("Add", args) is not None, "subsume precedes insertion"
                        subsumed.append(args)
                    case _:
                        raise AssertionError("unexpected reconstruction action")
            case _:
                raise AssertionError("unexpected reconstruction command")

    assert len(additions) == 1 and additions[0].name == ""
    assert len(additions[0].rules) == 1 and additions[0].rules[0].name == "fold"
    assert set(assignments) == {"sum"}
    root = canonical(assignments["sum"])
    assert len(rows) == 4
    assert canonical(rows["Num", (5,)]) == root
    children = tuple(canonical(rows["Num", (literal,)]) for literal in (2, 3))
    assert {canonical(c) for c in (*rows.values(), *locals_.values()) if isinstance(c, tuple)} == {root, *children}
    assert len({root, *children}) == 3
    assert [canonical(output) for (name, args), output in rows.items()
            if name == "Add" and tuple(map(canonical, args)) == children] == [root]
    assert [(tuple(map(canonical, key)), output) for key, output in sets] == [((root,), 5)]
    assert [tuple(map(canonical, args)) for args in subsumed] == [children]
