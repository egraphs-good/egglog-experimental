"""Per-graph input Program history shapes, independent of native retention."""

import unittest

from protobuf import Oneof
from protovalidate import ValidationError, validate

from gen.python.egglog.v1 import egglog_pb as ir


class HistorySchemaTests(unittest.TestCase):
    def test_recording_is_default_off_outside_logical_options(self):
        self.assertFalse(ir.CreateEGraphRequest().record_history)
        self.assertEqual(ir.CreateEGraphRequest().to_binary(), b"")
        self.assertEqual(ir.CreateEGraphRequest(record_history=True).to_binary(), b"\x38\x01")
        self.assertNotIn("record_history", ir.EGraphOptions.__annotations__)

    def test_get_history_selects_one_graph(self):
        for handle in (0, 1, 2**64 - 1):
            with self.subTest(handle=handle):
                request = ir.GetHistoryRequest(egraph_id=handle)
                validate(request)
                self.assertEqual(type(request).from_binary(request.to_binary()), request)

    def test_history_preserves_addition_order_and_named_and_inline_runs(self):
        fact = ir.Fact(kind=Oneof("eq", ir.Equality(lhs=0, rhs=1)))
        rule = ir.Rule(
            kind=Oneof("rule", ir.RuleBody(query=[fact, fact])),
            eval_mode=ir.RuleEvalMode.SEMINAIVE,
        )
        selections = [
            ir.RulesetSelection(kind=Oneof("name", "g")),
            ir.RulesetSelection(kind=Oneof("ruleset", ir.Ruleset(rules=[rule]))),
        ]
        run = ir.Command(kind=Oneof("run", ir.Run(rulesets=selections)))
        addition = ir.Command(kind=Oneof("add_rules", ir.AddRules(name="g", rules=[rule])))
        program = ir.Program(
            sorts=[ir.Sort(kind=Oneof("eq", "E"))],
            nodes=[ir.Node(sort_id=0, kind=Oneof("var", name)) for name in ("a", "b")],
            commands=[run, addition, run, addition],
        )
        for decoded in (
            ir.Program.from_binary(program.to_binary()),
            ir.Program.from_json(program.to_json()),
        ):
            validate(decoded)
            self.assertEqual(decoded, program)
            self.assertEqual(decoded.commands[1].kind.value.rules[0].kind.value.query, [fact, fact])

    def test_exported_history_uses_ordinary_program_validation(self):
        validate(ir.Program())
        with self.assertRaises(TypeError):
            ir.Program(rulesets=[])
        with self.assertRaises(ValidationError):
            validate(ir.Program(commands=[
                ir.Command(kind=Oneof("add_rules", ir.AddRules(rules=[ir.Rule()]))),
            ]))


if __name__ == "__main__":
    unittest.main()
