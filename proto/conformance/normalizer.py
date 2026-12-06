"""Structural comparison for the first-order constant-folding fixture."""

from collections import defaultdict

from google.protobuf import descriptor_pool, message_factory


class UnsupportedProgram(ValueError):
    """The bounded normalizer cannot assign an unambiguous rooted ordering."""


def schema_messages(generated):
    """Bridge the generated SDK descriptors to Google's schema-derived TextProto."""
    pool = descriptor_pool.DescriptorPool()
    seen = set()

    def register(file):
        if file.name not in seen:
            for dependency in file.dependencies:
                register(dependency)
            pool.AddSerializedFile(file.proto.to_binary())
            seen.add(file.name)

    register(generated.Program.desc().file)
    return {
        name: message_factory.GetMessageClass(pool.FindMessageTypeByName(f"egglog.v1.{name}"))
        for name in (
            "Program", "CreateEGraphRequest", "CreateEGraphResponse",
            "RunProgramRequest", "RunProgramResponse", "GetHistoryRequest",
        )
    }


def normalize(program):
    """Canonicalize an admitted Program for cross-frontend comparison.

    Declarations anchor the setup order by exact names. Ordered syntax roots
    anchor a postorder traversal of the expression DAG. Exact typed syntax
    receives one node ID across all uses. Parameter display names are ignored.
    """
    if program.DESCRIPTOR.full_name != "egglog.v1.Program":
        raise TypeError("expected generated egglog.v1.Program")
    result = type(program)()
    result.CopyFrom(program)
    result.DiscardUnknownFields()
    if result != program:
        raise UnsupportedProgram("unknown protobuf fields")
    if result.user_defined_primitives:
        raise UnsupportedProgram("user-defined primitive bodies")

    names = set()
    for collection in (result.constructors, result.functions, result.relations):
        for declaration in collection:
            if declaration.name in names:
                raise UnsupportedProgram("duplicate callable names")
            names.add(declaration.name)
            if "param_names" in declaration.DESCRIPTOR.fields_by_name:
                declaration.ClearField("param_names")
        collection.sort(key=lambda declaration: declaration.name)
    sorts = []
    sort_ids = {}
    sort_keys = set()
    for sort in program.sorts:
        kind = sort.WhichOneof("kind")
        if kind not in {"eq", "primitive"} or (kind == "primitive" and sort.primitive.args):
            raise UnsupportedProgram("only nominal and nullary primitive sorts are supported")
        key = (kind, sort.eq if kind == "eq" else sort.primitive.name)
        if key in sort_keys:
            raise UnsupportedProgram(f"duplicate sort: {key[1]}")
        sort_keys.add(key)

    def sort_ref(index):
        if not 0 <= index < len(program.sorts):
            raise UnsupportedProgram(f"sort reference out of bounds: {index}")
        if index not in sort_ids:
            sort_ids[index] = len(sorts)
            sorts.append(program.sorts[index])
        return sort_ids[index]

    nodes = []
    node_ids = {}
    structural_ids = {}
    scalar_kinds = {"i64", "f64_bits", "string", "bool", "unit", "big_int", "big_rat", "rational"}
    for index, node in enumerate(program.nodes):
        kind = node.WhichOneof("kind")
        if not node.HasField("sort_id"):
            raise UnsupportedProgram("node sort_id must be explicit")
        if not 0 <= node.sort_id < len(program.sorts):
            raise UnsupportedProgram(f"sort reference out of bounds: {node.sort_id}")
        if kind == "get_cost" and (
            node.get_cost >= index or not program.nodes[node.get_cost].HasField("call")
        ):
            raise UnsupportedProgram("get_cost needs a preceding Call target")
        if kind == "call" and any(child >= index for child in node.call.args):
            raise UnsupportedProgram("expression children must precede their parent")
        if kind == "primitive_value" and node.primitive_value.WhichOneof("value") not in scalar_kinds:
            raise UnsupportedProgram("only scalar primitive values are supported")
        if kind not in {"var", "binding", "call", "get_cost", "primitive_value"}:
            raise UnsupportedProgram(f"node kind: {kind}")

    def node_ref(index):
        if not 0 <= index < len(program.nodes):
            raise UnsupportedProgram(f"node reference out of bounds: {index}")
        pending = [(index, False)]
        while pending:
            current, children_scheduled = pending.pop()
            if current in node_ids:
                continue
            source = program.nodes[current]
            if not children_scheduled:
                kind = source.WhichOneof("kind")
                children = source.call.args if kind == "call" else [source.get_cost] if kind == "get_cost" else ()
                if children:
                    pending.append((current, True))
                    pending.extend((child, False) for child in reversed(children) if child not in node_ids)
                    continue
            node = type(source)()
            node.CopyFrom(source)
            node.sort_id = sort_ref(node.sort_id)
            if node.WhichOneof("kind") == "call":
                node.call.args[:] = [node_ids[child] for child in node.call.args]
            elif node.HasField("get_cost"):
                node.get_cost = node_ids[node.get_cost]
            # Canonical child and sort indices make this a shallow key even for
            # a deep DAG. Oneof selection and optional field presence survive.
            key = node.SerializeToString(deterministic=True)
            if key not in structural_ids:
                structural_ids[key] = len(nodes)
                nodes.append(node)
            node_ids[current] = structural_ids[key]
        return node_ids[index]

    def row_target(index):
        if not 0 <= index < len(program.nodes) or not program.nodes[index].HasField("call"):
            raise UnsupportedProgram("row target must index a Call node")
        return node_ref(index)

    def equality_refs(equality):
        if not equality.HasField("lhs") or not equality.HasField("rhs"):
            raise UnsupportedProgram("incomplete Equality")
        equality.lhs = node_ref(equality.lhs)
        equality.rhs = node_ref(equality.rhs)

    def fact_refs(facts):
        for fact in facts:
            match fact.WhichOneof("kind"):
                case "expr":
                    fact.expr = node_ref(fact.expr)
                case "eq":
                    equality_refs(fact.eq)
                case _:
                    raise UnsupportedProgram("missing Fact")

    def action_refs(action):
        kind = action.WhichOneof("kind")
        if kind == "term":
            action.term = node_ref(action.term)
        elif kind == "set":
            if not action.set.HasField("target") or not action.set.HasField("value"):
                raise UnsupportedProgram("incomplete Set")
            action.set.target = row_target(action.set.target)
            action.set.value = node_ref(action.set.value)
        elif kind in {"delete", "subsume"}:
            setattr(action, kind, row_target(getattr(action, kind)))
        elif kind == "union":
            equality_refs(action.union)
        elif kind == "let":
            if not action.let.HasField("value"):
                raise UnsupportedProgram("incomplete action Let")
            action.let.value = node_ref(action.let.value)
        elif kind == "fresh":
            if not action.fresh.HasField("sort_id"):
                raise UnsupportedProgram("incomplete Fresh")
            action.fresh.sort_id = sort_ref(action.fresh.sort_id)
        elif kind == "set_cost":
            if not action.set_cost.HasField("target") or not action.set_cost.HasField("cost"):
                raise UnsupportedProgram("incomplete SetCost")
            action.set_cost.target = row_target(action.set_cost.target)
            action.set_cost.cost = node_ref(action.set_cost.cost)
        else:
            raise UnsupportedProgram(f"action kind: {kind}")

    def rule_refs(rule):
        if rule.WhichOneof("kind") != "rule":
            raise UnsupportedProgram("only RuleBody rules are supported")
        fact_refs(rule.rule.query)
        for action in rule.rule.actions:
            action_refs(action)

    def command_refs(command):
        kind = command.WhichOneof("kind")
        if kind == "let":
            if not command.let.HasField("binding") or not command.let.HasField("value"):
                raise UnsupportedProgram("incomplete Let")
            command.let.binding = node_ref(command.let.binding)
            command.let.value = node_ref(command.let.value)
        elif kind == "action":
            action_refs(command.action)
        elif kind == "add_rules":
            for rule in command.add_rules.rules:
                rule_refs(rule)
        elif kind == "run":
            for selection in command.run.rulesets:
                selection_kind = selection.WhichOneof("kind")
                if selection_kind == "ruleset":
                    for rule in selection.ruleset.rules:
                        rule_refs(rule)
                elif selection_kind != "name":
                    raise UnsupportedProgram("missing ruleset selection")
        elif kind == "loop":
            for child in command.loop.body:
                command_refs(child)
            fact_refs(command.loop.until)
        elif kind == "seq":
            for child in command.seq.commands:
                command_refs(child)
        elif kind == "fail":
            command_refs(command.fail)
        elif kind in {"check", "prove"}:
            fact_refs(getattr(command, kind).facts)
        elif kind == "extract":
            command.extract.roots[:] = [node_ref(index) for index in command.extract.roots]
        elif kind != "freeze":
            raise UnsupportedProgram(f"command kind: {kind}")

    for collection in (result.constructors, result.functions, result.relations):
        for declaration in collection:
            declaration.inputs[:] = [sort_ref(index) for index in declaration.inputs]
            if declaration.DESCRIPTOR.name != "Relation":
                if not declaration.HasField("output"):
                    raise UnsupportedProgram("declaration output must be explicit")
                declaration.output = sort_ref(declaration.output)
            if declaration.DESCRIPTOR.name == "Constructor" and declaration.HasField("cost"):
                declaration.cost = node_ref(declaration.cost)
            if declaration.DESCRIPTOR.name == "Function" and declaration.HasField("merge"):
                raise UnsupportedProgram("function merge binders")
    for command in result.commands:
        command_refs(command)

    leaves = defaultdict(list)
    for index, node in enumerate(program.nodes):
        if index in node_ids:
            continue
        kind = node.WhichOneof("kind")
        if kind == "binding":
            continue
        if kind not in {"var", "primitive_value"}:
            raise UnsupportedProgram("unanchored call")
        key_node = type(node)()
        key_node.CopyFrom(node)
        key_node.sort_id = 0
        leaves[(program.sorts[node.sort_id].SerializeToString(deterministic=True),
                key_node.SerializeToString(deterministic=True))].append(index)
    for key in sorted(leaves):
        for index in leaves[key]:
            node_ref(index)
    for index in sorted(
        set(range(len(program.sorts))) - sort_ids.keys(),
        key=lambda index: program.sorts[index].SerializeToString(deterministic=True),
    ):
        sort_ref(index)
    del result.nodes[:]
    result.nodes.extend(nodes)
    del result.sorts[:]
    result.sorts.extend(sorts)
    assert len(result.sorts) == len(program.sorts)
    return result
