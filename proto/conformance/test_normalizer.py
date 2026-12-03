"""Ordering tests and structural checks of the documented wire fixtures."""

import random
import re
import unittest
from pathlib import Path

from google.protobuf import text_format
from normalizer import UnsupportedProgram, normalize, schema_messages
from observations import assert_snapshot
from protovalidate import validate

from gen.python.egglog.v1 import egglog_pb as generated

HERE = Path(__file__).resolve().parent
TYPES = schema_messages(generated)
Program = TYPES["Program"]


def example_blocks():
    example = (HERE.parent / "examples" / "constant-folding.md").read_text()
    return re.findall(r"^```textproto\n(.*?)^```", example, re.S | re.M)


def fixture():
    return text_format.Parse('''
        sorts { eq: "Math" doc: "type metadata" }
        sorts { primitive { name: "i64" } }
        nodes { sort_id: 0 binding: "sum" }
        nodes { sort_id: 1 primitive_value { i64: 5 } }
        nodes { sort_id: 0 call { func: "Num" args: 1 } }
        nodes { sort_id: 0 var: "e" }
        nodes { sort_id: 0 call { func: "Add" args: 2 args: 2 } }
        constructors { name: "Num" inputs: 1 doc: "constructor metadata" }
        constructors { name: "Add" inputs: 0 inputs: 0 }
        commands { add_rules { rules { name: "fold" eval_mode: RULE_EVAL_MODE_SEMINAIVE
            rule { query { eq { lhs: 3 rhs: 4 } }
                   query { eq { lhs: 3 rhs: 4 } }
                   actions { union { lhs: 3 rhs: 2 } } } } } }
        commands { let { binding: 0 value: 4 } }
        commands { run { rulesets { name: "" } } }
        commands { check { facts { eq { lhs: 0 rhs: 2 } } facts { eq { lhs: 0 rhs: 4 } } } }
        commands { extract { roots: 0 variants: 2 extractor: EXTRACTOR_TREE } }
        commands { freeze {} }
    ''', Program())


class OrderingTests(unittest.TestCase):
    def test_valid_permutations_and_idempotence(self):
        original = fixture()
        expected = normalize(original)
        for seed in range(30):
            # Assign positions by randomly choosing ready nodes. The shared
            # child of Add must precede it in every valid input permutation.
            rng = random.Random(seed)
            order = []
            while len(order) < len(original.nodes):
                ready = [i for i, node in enumerate(original.nodes)
                         if i not in order and set(node.call.args) <= set(order)]
                order.append(rng.choice(ready))
            ids = {old: new for new, old in enumerate(order)}
            changed = Program()
            changed.CopyFrom(original)
            del changed.nodes[:]
            changed.nodes.extend(original.nodes[i] for i in order)
            for node in changed.nodes:
                if node.HasField("call"):
                    node.call.args[:] = [ids[i] for i in node.call.args]
            body = changed.commands[0].add_rules.rules[0].rule
            for eq in [fact.eq for fact in body.query] + [body.actions[0].union] + [
                fact.eq for fact in changed.commands[3].check.facts
            ]:
                eq.lhs, eq.rhs = ids[eq.lhs], ids[eq.rhs]
            assignment = changed.commands[1].let
            assignment.binding, assignment.value = ids[assignment.binding], ids[assignment.value]
            changed.commands[4].extract.roots[:] = [ids[0]]
            changed.constructors.reverse()
            self.assertEqual(normalize(changed), expected)
        self.assertEqual(normalize(expected), expected)
        self.assertEqual(original, fixture())

    def test_sharing_and_duplicate_fact_occurrences(self):
        normalized = normalize(fixture())
        body = normalized.commands[0].add_rules.rules[0].rule
        self.assertEqual(len(body.query), 2)
        self.assertEqual(body.query[0], body.query[1])
        parent = body.query[0].eq.rhs
        lhs, rhs = normalized.nodes[parent].call.args
        self.assertEqual(lhs, rhs)
        self.assertLess(lhs, parent)
        self.assertEqual(normalized.nodes[lhs].call.func, "Num")
        self.assertLess(normalized.nodes[lhs].call.args[0], lhs)

    def test_rejects_forward_edges_and_self_edges_even_on_unreferenced_nodes(self):
        for child in (5, 6):
            broken = fixture()
            broken.nodes.add(sort_id=0).call.func = "Add"
            broken.nodes[5].call.args.append(child)
            broken.nodes.add(sort_id=0, var="unused")
            with self.subTest(child=child), self.assertRaisesRegex(
                UnsupportedProgram, "children must precede"
            ):
                normalize(broken)

    def test_cardinality_and_unreferenced_leaves(self):
        original = fixture()
        original.nodes.add(sort_id=0, binding="unused")
        original.nodes.add(sort_id=1).primitive_value.i64 = 5
        original.nodes.add(sort_id=1).primitive_value.i64 = 5
        original.sorts.add(eq="Unused", doc="")
        normalized = normalize(original)
        self.assertEqual(len(normalized.nodes), len(original.nodes))
        self.assertEqual(len(normalized.sorts), len(original.sorts))
        self.assertEqual(normalize(normalized), normalized)

    def test_duplicate_concrete_sorts_are_rejected_even_if_unused(self):
        for duplicate in ('eq: "Math" doc: "different"', 'primitive { name: "i64" }'):
            program = fixture()
            text_format.Parse(duplicate, program.sorts.add())
            with self.subTest(duplicate=duplicate), self.assertRaisesRegex(
                UnsupportedProgram, "duplicate sort"
            ):
                normalize(program)

    def test_changes_to_ordered_content_remain_visible(self):
        original = fixture()
        expected = normalize(original)
        changes = {
            "variable": lambda p: setattr(p.nodes[3], "var", "renamed"),
            "constructor metadata": lambda p: setattr(p.constructors[0], "doc", ""),
            "fact order": lambda p: p.commands[3].check.facts.reverse(),
            "duplicate fact": lambda p: p.commands[0].add_rules.rules[0].rule.query.pop(),
            "command order": lambda p: p.commands.reverse(),
            "value": lambda p: setattr(p.nodes[1].primitive_value, "i64", 6),
        }
        for label, change in changes.items():
            with self.subTest(label=label):
                changed = fixture()
                change(changed)
                self.assertNotEqual(normalize(changed), expected)

    def test_unknown_fields_and_unanchored_calls_are_rejected(self):
        original = fixture()
        with self.assertRaisesRegex(UnsupportedProgram, "unknown protobuf fields"):
            normalize(Program.FromString(original.SerializeToString() + bytes.fromhex("a00601")))
        original.nodes.add(sort_id=0).call.func = "unused"
        with self.assertRaisesRegex(UnsupportedProgram, "unanchored call"):
            normalize(original)

    def test_worked_request_and_response_frames(self):
        blocks = example_blocks()
        messages = (
            "CreateEGraphRequest", "CreateEGraphResponse", "RunProgramRequest",
            "RunProgramRequest", "RunProgramResponse", "RunProgramResponse",
            "RunProgramResponse", "RunProgramResponse", "RunProgramResponse",
        )
        self.assertEqual(len(blocks), len(messages))
        for block, name in zip(blocks, messages, strict=True):
            message = text_format.Parse(block, TYPES[name]())
            validate(getattr(generated, name).from_binary(message.SerializeToString()))
        request = text_format.Parse(blocks[2], TYPES["RunProgramRequest"]())
        freeze = text_format.Parse(blocks[3], TYPES["RunProgramRequest"]())
        request.program.commands.extend(freeze.program.commands)
        expected = text_format.Parse((HERE / "constant-folding.expected.textproto").read_text(), Program())
        self.assertEqual(normalize(request.program), expected)
        self.assertEqual(normalize(expected), expected)
        run, extraction, snapshot, end, error = [
            text_format.Parse(block, TYPES["RunProgramResponse"]()) for block in blocks[4:]
        ]
        self.assertTrue(run.output.outputs[0].run.updated)
        variant = extraction.output.outputs[0].extraction.roots[0].variants[0]
        self.assertEqual(extraction.output.nodes[variant.cost].primitive_value.i64, 2)
        producer = extraction.output.nodes[variant.term].call
        self.assertEqual(producer.func, "Num")
        self.assertEqual(extraction.output.nodes[producer.args[0]].primitive_value.i64, 5)
        assert_snapshot(snapshot.output.outputs[0].snapshot)
        self.assertFalse(end.output.outputs)
        self.assertEqual(error.error.context.commands[0].add_rules.name, "reject")

    def test_snapshot_rejects_subsumption_before_the_row_exists(self):
        frame = text_format.Parse(example_blocks()[6], TYPES["RunProgramResponse"]())
        export = frame.output.outputs[0].snapshot
        commands = export.program.commands
        union = next(i for i, c in enumerate(commands) if c.HasField("action") and c.action.HasField("union"))
        subsume = next(i for i, c in enumerate(commands) if c.HasField("action") and c.action.HasField("subsume"))
        reordered = type(commands[subsume])()
        reordered.CopyFrom(commands[subsume])
        del commands[subsume]
        commands.insert(union, reordered)
        with self.assertRaisesRegex(AssertionError, "subsume precedes insertion"):
            assert_snapshot(export)


if __name__ == "__main__":
    unittest.main()
