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


def example_frames():
    example = (HERE.parent / "examples" / "constant-folding.md").read_text()
    blocks = re.findall(r"^```textproto\n(.*?)^```", example, re.S | re.M)
    frames = (
        ("create", "CreateEGraphRequest"), ("created", "CreateEGraphResponse"),
        ("run", "RunProgramRequest"), ("report", "RunProgramResponse"),
        ("extraction", "RunProgramResponse"), ("run_end", "RunProgramResponse"),
        ("freeze", "RunProgramRequest"), ("snapshot", "RunProgramResponse"),
        ("freeze_end", "RunProgramResponse"), ("late_run", "RunProgramRequest"),
        ("error", "RunProgramResponse"),
    )
    return {label: text_format.Parse(block, TYPES[name]())
            for (label, name), block in zip(frames, blocks, strict=True)}


def fixture():
    return text_format.Parse('''
        sorts { eq: "Math" doc: "type metadata" }
        sorts { primitive { name: "i64" } }
        nodes { sort_id: 0 binding: "sum" }
        nodes { sort_id: 1 primitive_value { i64: 5 } }
        nodes { sort_id: 0 call { func: "Num" args: 1 } }
        nodes { sort_id: 0 var: "e" }
        nodes { sort_id: 0 call { func: "Add" args: 2 args: 2 } }
        constructors { name: "Num" inputs: 1 output: 0 doc: "constructor metadata" }
        constructors { name: "Add" inputs: 0 inputs: 0 output: 0 }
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

    def test_duplicate_actions_survive_scalar_sharing(self):
        program = fixture()
        body = program.commands[0].add_rules.rules[0].rule
        program.nodes.add().CopyFrom(program.nodes[1])
        copied_value = len(program.nodes) - 1
        target = len(program.nodes)
        call = program.nodes.add(sort_id=1).call
        call.func = "value"
        call.args.append(3)
        for value in (1, copied_value):
            body.actions.add().set.target = target
            body.actions[-1].set.value = value
        program.functions.add(name="value", inputs=[0], output=1)
        normalized = normalize(program)
        actions = normalized.commands[0].add_rules.rules[0].rule.actions
        self.assertEqual([action.WhichOneof("kind") for action in actions], ["union", "set", "set"])
        self.assertEqual(actions[1], actions[2])
        self.assertEqual(normalized.nodes[actions[1].set.value].primitive_value.i64, 5)

    def test_row_targets_and_cost_read_relocate_to_shared_call(self):
        program = text_format.Parse('''
            sorts { primitive { name: "i64" } } sorts { eq: "E" }
            nodes { sort_id: 0 primitive_value { i64: 0 } }
            nodes { sort_id: 1 call { func: "C" } }
            nodes { sort_id: 1 call { func: "C" } }
            nodes { sort_id: 0 get_cost: 2 }
            commands { action { subsume: 1 } }
            commands { action { set_cost { target: 2 cost: 0 } } }
            commands { action { delete: 2 } }
            commands { extract { roots: 3 variants: 1 extractor: EXTRACTOR_TREE } }
        ''', Program())
        normalized = normalize(program)
        subsume, set_cost, delete, extract = normalized.commands
        self.assertEqual(subsume.action.subsume, 0)
        self.assertEqual(set_cost.action.set_cost.target, 0)
        self.assertEqual(delete.action.delete, 0)
        self.assertEqual(normalized.nodes[extract.extract.roots[0]].get_cost, 0)
        self.assertEqual(normalize(normalized), normalized)
        program.commands[0].action.subsume = 0
        with self.assertRaisesRegex(UnsupportedProgram, "row target must index a Call node"):
            normalize(program)
        program.commands[0].action.subsume = 1
        program.nodes[3].get_cost = 3
        with self.assertRaisesRegex(UnsupportedProgram, "get_cost needs a preceding Call target"):
            normalize(program)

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

    def test_unreferenced_leaves_and_sorts(self):
        original = fixture()
        original.nodes.add(sort_id=1).primitive_value.i64 = 5
        original.nodes.add(sort_id=1).primitive_value.i64 = 5
        original.sorts.add(eq="Unused", doc="")
        normalized = normalize(original)
        self.assertEqual(len(normalized.nodes), len(original.nodes) - 2)
        original.nodes.add(sort_id=0, binding="unused")
        original.nodes.add(sort_id=1, binding="sum")
        self.assertEqual(normalize(original), normalized)
        self.assertEqual(len(normalized.sorts), len(original.sorts))
        self.assertEqual(normalize(normalized), normalized)

        original.nodes.add(sort_id=len(original.sorts), binding="invalid")
        with self.assertRaisesRegex(UnsupportedProgram, "sort reference out of bounds"):
            normalize(original)

    def test_shared_and_copied_scalars_compare_equal(self):
        shared = Program()
        for sort, payload in (
            ("i64", "i64: 0"), ("f64", "f64_bits: 0"), ("String", 'string: ""'),
            ("bool", "bool: false"), ("Unit", "unit {}"), ("BigInt", 'big_int: "-9"'),
            ("BigRat", 'big_rat { numerator: "-2" denominator: "3" }'),
            ("Rational", "rational { numerator: -2 denominator: 3 }"),
        ):
            index = len(shared.sorts)
            shared.sorts.add().primitive.name = sort
            text_format.Parse(payload, shared.nodes.add(sort_id=index).primitive_value)
        original_ids = list(range(len(shared.nodes)))
        roots = shared.commands.add().extract.roots
        roots.extend(original_ids * 2)
        copied = Program()
        copied.CopyFrom(shared)
        copied.nodes.extend(shared.nodes)
        copied.commands[0].extract.roots[:] = range(len(copied.nodes))
        normalized = normalize(copied)
        self.assertEqual(normalized, normalize(shared))
        self.assertEqual(normalized.commands[0].extract.roots, original_ids * 2)
        self.assertEqual(normalize(normalized), normalized)

        # The structural comparator keeps the sort annotation in the key,
        # even before a receiver checks whether a value matches that sort.
        differently_typed = Program()
        differently_typed.CopyFrom(shared)
        differently_typed.nodes.add().CopyFrom(shared.nodes[0])
        differently_typed.nodes[-1].sort_id = 1
        differently_typed.commands[0].extract.roots.append(len(shared.nodes))
        result = normalize(differently_typed)
        self.assertEqual(len(result.nodes), len(shared.nodes) + 1)
        self.assertNotEqual(result.commands[0].extract.roots[0], result.commands[0].extract.roots[-1])

    def test_float_bits_are_exact(self):
        program = Program()
        program.sorts.add().primitive.name = "f64"
        # +0, -0, two quiet NaNs with different payloads, and a copy.
        bits = [0, 1 << 63, 0x7FF8000000000001, 0x7FF8000000000002, 0x7FF8000000000001]
        for value in bits:
            program.nodes.add(sort_id=0).primitive_value.f64_bits = value
        program.commands.add().extract.roots.extend(range(len(bits)))
        normalized = normalize(program)
        self.assertEqual([n.primitive_value.f64_bits for n in normalized.nodes], bits[:4])
        self.assertEqual(normalized.commands[0].extract.roots, [0, 1, 2, 3, 2])

    def test_scalar_sort_presence_is_required(self):
        program = fixture()
        program.nodes[1].ClearField("sort_id")
        with self.assertRaisesRegex(UnsupportedProgram, "sort_id must be explicit"):
            normalize(program)

    def test_shared_and_copied_bindings_variables_and_calls_compare_equal(self):
        for expression in ('binding: "slot"', 'var: "x"', 'call { func: "read_value" }',
                           'call { func: "egglog.core.i64.add" args: 0 args: 0 }'):
            with self.subTest(expression=expression):
                shared = Program()
                shared.sorts.add().primitive.name = "i64"
                shared.functions.add(name="read_value", output=0)
                shared.nodes.add(sort_id=0).primitive_value.i64 = 1
                text_format.Parse(expression, shared.nodes.add(sort_id=0))
                shared.commands.add().extract.roots.extend([1, 1])
                separate = Program()
                separate.CopyFrom(shared)
                separate.nodes.add().CopyFrom(shared.nodes[1])
                separate.commands[0].extract.roots[1] = 2
                normalized = normalize(separate)
                self.assertEqual(normalize(shared), normalized)
                left, right = normalized.commands[0].extract.roots
                self.assertEqual(left, right)

    def test_distinct_resolved_sorts_preserve_distinct_nodes(self):
        program = text_format.Parse('''
            sorts { eq: "t" } sorts { primitive { name: "t" } }
            nodes { sort_id: 0 var: "x" } nodes { sort_id: 1 var: "x" }
            nodes { sort_id: 0 call { func: "identity" args: 0 } }
            nodes { sort_id: 1 call { func: "identity" args: 1 } }
            commands { prove { facts { eq { lhs: 3 rhs: 3 } } } }
            commands { prove { facts { eq { lhs: 2 rhs: 2 } } } }
        ''', Program())
        result = normalize(program)
        self.assertEqual([sort.WhichOneof("kind") for sort in result.sorts], ["primitive", "eq"])
        self.assertEqual([node.sort_id for node in result.nodes], [0, 0, 1, 1])
        self.assertEqual([c.prove.facts[0].eq.lhs for c in result.commands], [1, 3])

    def test_seq_binders_and_proof_occurrences_survive_structural_sharing(self):
        program = text_format.Parse('''
            sorts { primitive { name: "i64" } }
            nodes { sort_id: 0 var: "x" } nodes { sort_id: 0 var: "x" }
            nodes { sort_id: 0 primitive_value { i64: 1 } }
            nodes { sort_id: 0 primitive_value { i64: 2 } }
            commands { seq {
                commands { action { let { name: "x" value: 2 } } }
                commands { action { term: 0 } }
            } }
            commands { seq {
                commands { action { let { name: "x" value: 3 } } }
                commands { action { term: 1 } }
                commands { fail { prove { facts { eq { lhs: 2 rhs: 3 } }
                                          facts { eq { lhs: 2 rhs: 3 } } } } }
            } }
            commands { seq {} }
        ''', Program())
        result = normalize(program)
        first, second, empty = [c.seq.commands for c in result.commands]
        self.assertEqual([len(first), len(second), len(empty)], [2, 3, 0])
        self.assertTrue(result.commands[2].HasField("seq"))
        self.assertEqual(first[1].action.term, second[1].action.term)
        self.assertEqual(result.nodes[first[1].action.term].var, "x")
        self.assertEqual([result.nodes[c.action.let.value].primitive_value.i64
                          for c in (first[0], second[0])], [1, 2])
        proof_facts = second[2].fail.prove.facts
        self.assertEqual(len(proof_facts), 2)
        self.assertEqual(proof_facts[0], proof_facts[1])
        self.assertEqual((proof_facts[0].eq.lhs, proof_facts[0].eq.rhs),
                         (first[0].action.let.value, second[0].action.let.value))
        self.assertEqual(normalize(result), result)

    def test_ignores_only_parameter_display_names_on_declarations(self):
        program = fixture()
        program.functions.add(name="value", inputs=[0], output=1)
        program.relations.add(name="used", inputs=[0])
        expected = normalize(program)
        for decl in (*program.constructors, *program.functions, *program.relations):
            decl.param_names.extend(f"x{i}" for i in range(len(decl.inputs)))
        self.assertEqual(normalize(program), expected)
        self.assertEqual(program.functions[0].param_names, ["x0"])

    def test_deep_asymmetric_dag_preserves_order_and_sharing(self):
        program = Program()
        program.sorts.add(eq="Math")
        program.nodes.add(sort_id=0, binding="seed")
        for index in range(1500):
            call = program.nodes.add(sort_id=0).call
            call.func = "Add"
            call.args.extend([0, index])
        program.commands.add().extract.roots.extend([1500, 0, 1500])
        self.assertEqual(normalize(program), program)
        reversed_args = Program()
        reversed_args.CopyFrom(program)
        reversed_args.nodes[-1].call.args.reverse()
        self.assertNotEqual(normalize(reversed_args), program)

    def test_deep_dag_with_exponentially_many_unfolded_occurrences(self):
        # Two records for the same expression at every level. A recursive
        # tree key would expand 2**1500 leaves just to compare the two roots.
        program = Program()
        program.sorts.add(eq="Math")
        program.nodes.add(sort_id=0, binding="seed")
        program.nodes.add(sort_id=0, binding="seed")
        for index in range(0, 3000, 2):
            for args in ([index, index + 1], [index + 1, index]):
                call = program.nodes.add(sort_id=0).call
                call.func = "Add"
                call.args.extend(args)
        program.commands.add().extract.roots.extend([3000, 3001])
        result = normalize(program)
        self.assertEqual(len(result.nodes), 1501)
        self.assertEqual(result.commands[0].extract.roots, [1500, 1500])
        for index in range(1, len(result.nodes)):
            self.assertEqual(result.nodes[index].call.args, [index - 1, index - 1])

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
            "present empty doc": lambda p: setattr(p.constructors[1], "doc", ""),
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
        frames = example_frames()
        for message in frames.values():
            sdk_type = getattr(generated, message.DESCRIPTOR.name)
            validate(sdk_type.from_binary(message.SerializeToString()))
        request = frames["run"].program
        self.assertEqual(len(request.nodes), 25)
        request.commands.extend(frames["freeze"].program.commands)
        expected = text_format.Parse((HERE / "constant-folding.expected.textproto").read_text(), Program())
        self.assertEqual(len(expected.nodes), 18)
        self.assertEqual(normalize(request), expected)
        self.assertEqual(normalize(expected), expected)
        run, extraction = frames["report"], frames["extraction"]
        self.assertTrue(run.output.outputs[0].run.updated)
        variant = extraction.output.outputs[0].extraction.roots[0].variants[0]
        self.assertEqual(extraction.output.nodes[variant.cost].primitive_value.i64, 2)
        producer = extraction.output.nodes[variant.term].call
        self.assertEqual(producer.func, "Num")
        self.assertEqual(extraction.output.nodes[producer.args[0]].primitive_value.i64, 5)
        assert_snapshot(frames["snapshot"].output.outputs[0].snapshot)
        for label in ("run_end", "freeze_end"):
            self.assertTrue(frames[label].HasField("output"))
            self.assertFalse(frames[label].output.outputs)
        self.assertEqual(frames["late_run"].program.commands[0].run.rulesets[0].name, "reject")
        self.assertEqual(frames["error"].error.context.commands[0].add_rules.name, "reject")

    def test_snapshot_rejects_allocating_a_class_after_row_restoration(self):
        export = example_frames()["snapshot"].output.outputs[0].snapshot
        commands = export.program.commands
        late_anchor = type(commands[2])()
        late_anchor.CopyFrom(commands[2])
        del commands[2]
        first_row = next(i for i, command in enumerate(commands) if command.action.HasField("union"))
        commands.insert(first_row + 1, late_anchor)
        with self.assertRaisesRegex(AssertionError, "expected complete Fresh prefix"):
            assert_snapshot(export)

    def test_snapshot_rejects_an_extra_late_fresh(self):
        export = example_frames()["snapshot"].output.outputs[0].snapshot
        commands = export.program.commands
        late = type(commands[2])()
        late.CopyFrom(commands[2])
        late.action.fresh.name = "extra"
        commands.insert(len(commands) - 1, late)
        with self.assertRaisesRegex(AssertionError, "unexpected reconstruction action"):
            assert_snapshot(export)

    def test_snapshot_rejects_duplicate_fresh_names(self):
        export = example_frames()["snapshot"].output.outputs[0].snapshot
        commands = export.program.commands
        commands[1].action.fresh.name = commands[0].action.fresh.name
        with self.assertRaisesRegex(AssertionError, "duplicate Fresh name"):
            assert_snapshot(export)

    def test_snapshot_rejects_aliasing_two_anchors(self):
        export = example_frames()["snapshot"].output.outputs[0].snapshot
        commands = export.program.commands
        # Alias the second anchor to the first and use Num(3) directly for
        # its former row references. The rows and outputs still describe
        # three classes, but one class has no anchor.
        unions = [c.action.union for c in commands if c.action.HasField("union")]
        first_anchor, second_anchor = unions[0].lhs, unions[1].lhs
        unanchored_row = unions[1].rhs
        unions[1].lhs, unions[1].rhs = first_anchor, second_anchor
        add = export.program.nodes[unions[3].rhs].call
        add.args[1] = unanchored_row
        with self.assertRaisesRegex(AssertionError, "one Fresh anchor per class"):
            assert_snapshot(export)

    def test_snapshot_rejects_subsumption_before_the_row_exists(self):
        frame = example_frames()["snapshot"]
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
