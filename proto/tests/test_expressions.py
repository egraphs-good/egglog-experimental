"""Wire fixtures for explicit facts, unions and scoped reconstruction."""

import unittest

from protobuf import Oneof
from protovalidate import ValidationError, validate

from gen.python.egglog.v1 import egglog_pb as ir


def action(kind, value):
    return ir.Command(kind=Oneof("action", ir.Action(kind=Oneof(kind, value))))


class ExpressionTests(unittest.TestCase):
    def test_fact_occurrences_do_not_collapse_shared_nested_calls(self):
        sorts = [ir.Sort(kind=Oneof("eq", "E"))]
        nodes = [ir.Node(sort_id=0, kind=Oneof("var", name)) for name in ("a", "b", "c", "d")]
        nodes.extend(ir.Node(sort_id=0, kind=Oneof("call", ir.Call(func=func, args=[arg])))
                     for func, arg in (("g", 2), ("g", 3), ("f", 4), ("f", 5)))
        left = ir.Fact(kind=Oneof("eq", ir.Equality(lhs=0, rhs=6)))
        right = ir.Fact(kind=Oneof("eq", ir.Equality(lhs=1, rhs=7)))
        constraint = ir.Fact(kind=Oneof("eq", ir.Equality(lhs=6, rhs=7)))
        commands = [
            ir.Command(kind=Oneof("check", ir.Check(facts=[left, right, left]))),
            ir.Command(kind=Oneof("prove", ir.Prove(facts=[constraint]))),
        ]
        program = ir.Program(nodes=nodes, sorts=sorts, commands=commands)
        validate(program)
        decoded = ir.Program.from_binary(program.to_binary())
        self.assertEqual(decoded.commands[0].kind.value.facts, [left, right, left])
        self.assertEqual(decoded.commands[1].kind.value.facts, [constraint])
        with self.assertRaises(ValidationError):
            validate(ir.Equality(lhs=0))
        with self.assertRaises(ValidationError):
            validate(ir.Node(kind=Oneof("var", "a")))

    def test_fresh_and_union_require_equality_sorts_and_in_range_references(self):
        sorts = [
            ir.Sort(kind=Oneof("eq", "E")),
            ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64"))),
            ir.Sort(kind=Oneof("eq", "Other")),
        ]
        nodes = [ir.Node(sort_id=index, kind=Oneof("var", name))
                 for index, name in enumerate(("a", "b", "c"))]
        for command in (
            action("fresh", ir.Fresh(name="a", sort_id=1)),
            action("fresh", ir.Fresh(name="a", sort_id=3)),
            action("union", ir.Equality(lhs=1, rhs=1)),
            action("union", ir.Equality(lhs=0, rhs=1)),
            action("union", ir.Equality(lhs=0, rhs=2)),
            action("union", ir.Equality(lhs=0, rhs=3)),
            action("let", ir.ActionLet(name="a", value=3)),
        ):
            with self.subTest(command=command), self.assertRaises(ValidationError):
                validate(ir.Program(sorts=sorts, nodes=nodes, commands=[command]))

    def test_relation_rows_can_be_bare_facts_but_not_equality_operands(self):
        program = ir.Program(
            sorts=[ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Unit")))],
            relations=[ir.Relation(name="R")],
            nodes=[
                ir.Node(sort_id=0, kind=Oneof("var", "x")),
                ir.Node(sort_id=0, kind=Oneof("call", ir.Call(func="R"))),
            ],
        )
        bare = ir.Fact(kind=Oneof("expr", 1))
        equality = ir.Fact(kind=Oneof("eq", ir.Equality(lhs=0, rhs=1)))
        for fact, accepted in ((bare, True), (equality, False)):
            rule = ir.Rule(
                eval_mode=ir.RuleEvalMode.SEMINAIVE,
                kind=Oneof("rule", ir.RuleBody(query=[fact])),
            )
            for kind, payload in (
                ("check", ir.Check(facts=[fact])),
                ("prove", ir.Prove(facts=[fact])),
                ("loop", ir.Loop(until=[fact])),
                ("add_rules", ir.AddRules(rules=[rule])),
                ("run", ir.Run(rulesets=[ir.RulesetSelection(
                    kind=Oneof("ruleset", ir.Ruleset(rules=[rule])),
                )])),
            ):
                program.commands = [ir.Command(kind=Oneof(kind, payload))]
                with self.subTest(kind=kind, accepted=accepted):
                    if accepted:
                        validate(program)
                    else:
                        with self.assertRaises(ValidationError):
                            validate(program)

    def test_reported_freeze_represents_empty_and_cyclic_classes_with_acyclic_nodes(self):
        sorts = [
            ir.Sort(kind=Oneof("eq", "E")),
            ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64"))),
            ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Vec", args=[0]))),
        ]
        nodes = [
            ir.Node(sort_id=0, kind=Oneof("var", "loop")),
            ir.Node(sort_id=2, kind=Oneof("primitive_value", ir.PrimitiveValue(
                value=Oneof("vec", ir.ValueList(items=[0])),
            ))),
            ir.Node(sort_id=0, kind=Oneof("call", ir.Call(func="Pack", args=[1]))),
            ir.Node(sort_id=1, kind=Oneof("primitive_value", ir.PrimitiveValue(value=Oneof("i64", 0)))),
            ir.Node(sort_id=0, kind=Oneof("binding", "root")),
        ]
        pack = ir.Call(func="Pack", args=[1])
        snapshot = ir.EGraphSnapshot(
            options=ir.EGraphOptions(cost_sort=1),
            program=ir.Program(
                sorts=sorts,
                nodes=nodes,
                constructors=[ir.Constructor(name="Pack", inputs=[2], output=0)],
                functions=[ir.Function(name="f", inputs=[0], output=0)],
                commands=[
                    action("fresh", ir.Fresh(name=name, sort_id=0))
                    for name in ("empty_0", "empty_1", "loop")
                ] + [
                    action("union", ir.Equality(lhs=0, rhs=2)),
                    action("set", ir.Set(target=ir.Call(func="f", args=[0]), value=0)),
                    action("set_cost", ir.SetCost(target=pack, cost=3)),
                    action("subsume", pack),
                    ir.Command(kind=Oneof("let", ir.Let(binding=4, value=0))),
                ],
            ),
        )
        validate(snapshot)
        for decoded in (
            ir.EGraphSnapshot.from_binary(snapshot.to_binary()),
            ir.EGraphSnapshot.from_json(snapshot.to_json()),
        ):
            validate(decoded)
            self.assertEqual(decoded, snapshot)
        snapshot.options.cost_sort = 0
        with self.assertRaises(ValidationError):
            validate(snapshot)

    def test_out_of_bounds_deferred_command_and_extraction_roots(self):
        sorts = [ir.Sort(kind=Oneof("eq", "E"))]
        for fields in (
            {"functions": [ir.Function(name="f", merge=0)]},
            {"user_defined_primitives": [ir.UserDefinedPrimitive(name="p", body=0)]},
            {"commands": [action("term", 0)]},
            {"commands": [ir.Command(kind=Oneof("check", ir.Check(
                facts=[ir.Fact(kind=Oneof("expr", 0))],
            )))]},
            {"commands": [ir.Command(kind=Oneof("prove", ir.Prove(
                facts=[ir.Fact(kind=Oneof("expr", 0))],
            )))]},
            {"commands": [ir.Command(kind=Oneof("loop", ir.Loop(
                until=[ir.Fact(kind=Oneof("expr", 0))],
            )))]},
            {"commands": [ir.Command(kind=Oneof("extract", ir.Extract(
                roots=[0], variants=1, extractor=ir.Extractor.TREE,
            )))]},
        ):
            with self.subTest(fields=fields), self.assertRaises(ValidationError):
                validate(ir.Program(sorts=sorts, **fields))
        response = ir.RunProgramOutput(outputs=[ir.CommandOutput(
            location=ir.CommandLocation(path=[0]),
            kind=Oneof("extraction", ir.ExtractResult(roots=[
                ir.ExtractedRoot(variants=[ir.ExtractedTerm(term=0, cost=1)]),
            ])),
        )])
        with self.assertRaises(ValidationError):
            validate(response)
        response.sorts = sorts
        response.nodes = [ir.Node(sort_id=0, kind=Oneof("call", ir.Call(func="A")))]
        with self.assertRaises(ValidationError):
            validate(response)
        response.outputs[0].kind.value.roots[0].variants[0].cost = 0
        validate(response)


if __name__ == "__main__":
    unittest.main()
