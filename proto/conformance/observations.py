"""Structural checks for the constant-folding reconstruction Program."""


def assert_snapshot(snapshot):
    """Check identities and retained rows for the constant-folding fixture."""
    program = snapshot.program
    cost_sort = program.sorts[snapshot.options.cost_sort]
    assert cost_sort.WhichOneof("kind") == "primitive" and cost_sort.primitive.name == "i64"
    assert snapshot.options.seminaive

    # Allocate all three classes before restoring rows and globals, then
    # restore the default ruleset with the saved bindings available.
    anchors = program.commands[:3]
    addition = program.commands[-1]
    assert addition.WhichOneof("kind") == "add_rules"
    assert addition.add_rules.name == ""
    assert len(addition.add_rules.rules) == 1 and addition.add_rules.rules[0].name == "fold"
    parents = {}
    locals_ = {}
    assert len(anchors) == 3
    for command in anchors:
        assert command.WhichOneof("kind") == "action" and command.action.WhichOneof("kind") == "fresh", (
            "expected complete Fresh prefix"
        )
        fresh = command.action.fresh
        assert fresh.name not in locals_, "duplicate Fresh name"
        assert program.sorts[fresh.sort_id].eq == "Math"
        locals_[fresh.name] = ("fresh", fresh.name)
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
    restored_rows = False
    for command in program.commands[3:-1]:
        match command.WhichOneof("kind"):
            case "let":
                assert not restored_rows, "expected global assignments before row restoration"
                binding = program.nodes[command.let.binding]
                assert binding.WhichOneof("kind") == "binding"
                assert binding.binding not in assignments
                assignments[binding.binding] = value(command.let.value)
            case "action":
                restored_rows = True
                action = command.action
                match action.WhichOneof("kind"):
                    case "term":
                        value(action.term)
                    case "union":
                        left = value(action.union.lhs)
                        right = value(action.union.rhs)
                        assert isinstance(left, tuple) and isinstance(right, tuple)
                        if left != right:
                            parents[right] = left
                    case "set":
                        target = program.nodes[action.set.target].call
                        assert target.func == "value"
                        sets.append((tuple(value(i) for i in target.args), value(action.set.value)))
                    case "subsume":
                        target = program.nodes[action.subsume].call
                        assert target.func == "Add"
                        args = tuple(value(i) for i in target.args)
                        assert constructor_row("Add", args) is not None, "subsume precedes insertion"
                        subsumed.append(args)
                    case _:
                        raise AssertionError("unexpected reconstruction action")
            case _:
                raise AssertionError("unexpected reconstruction command")

    assert set(assignments) == {"sum"}
    root = canonical(assignments["sum"])
    assert len(rows) == 4
    assert canonical(rows["Num", (5,)]) == root
    children = tuple(canonical(rows["Num", (literal,)]) for literal in (2, 3))
    classes = {root, *children}
    assert len(classes) == 3
    assert set(map(canonical, rows.values())) == classes
    assert set(map(canonical, locals_.values())) == classes, "expected one Fresh anchor per class"
    assert [canonical(output) for (name, args), output in rows.items()
            if name == "Add" and tuple(map(canonical, args)) == children] == [root]
    assert [(tuple(map(canonical, key)), output) for key, output in sets] == [((root,), 5)]
    assert [tuple(map(canonical, args)) for args in subsumed] == [children]
