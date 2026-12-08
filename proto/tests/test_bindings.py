"""Portable schema, declaration namespaces and logical options."""

import json
import unittest
from protobuf import Oneof
from protovalidate import ValidationError, validate
from gen.python.egglog.v1 import egglog_pb as ir


class SemanticHeaderTests(unittest.TestCase):
    def test_wire_schema_has_no_host_lifecycle_messages(self):
        descriptor = ir.Program.desc().file.proto
        self.assertEqual(descriptor.service, [])
        names = {message.name for message in descriptor.message_type}
        self.assertTrue({"Program", "BuiltinCatalog", "EGraphSnapshot", "RunProgramResponse"} <= names)
        self.assertFalse({name for name in names if name.endswith("Request")})
        self.assertFalse({"CreateEGraphResponse", "CloneEGraphResponse", "DestroyEGraphResponse"} & names)
        options = next(message for message in descriptor.message_type if message.name == "EGraphOptions")
        self.assertEqual({field.name for field in options.field}, {"execution_mode", "seminaive"})
        self.assertIn("cost_sort", options.reserved_name)
        self.assertTrue(any(tags.start <= 1 < tags.end for tags in options.reserved_range))

    def test_snapshot_preserves_seminaive_presence(self):
        for seminaive in (None, False, True):
            with self.subTest(seminaive=seminaive):
                options = ir.EGraphOptions(seminaive=seminaive)
                snapshot = ir.EGraphSnapshot(options=options, program=ir.Program())
                validate(snapshot)
                restored = ir.EGraphSnapshot.from_binary(snapshot.to_binary())
                self.assertEqual(restored, snapshot)
                self.assertEqual(restored.options.has_field("seminaive"), seminaive is not None)
                self.assertIs(restored.options.seminaive, False if seminaive is None else seminaive)

    def test_sort_kinds_may_share_a_name_but_callables_may_not(self):
        callable_ = ir.Constructor(
            name="MakePair", inputs=[1], output=0,
        )
        sorts = [
            ir.Sort(kind=Oneof("eq", "Pair")),
            ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Pair", args=[0, 0]))),
        ]
        program = ir.Program(sorts=sorts, constructors=[callable_])
        validate(program)
        self.assertEqual(ir.Program.from_binary(program.to_binary()), program)
        colliding_declarations = {
            "constructors": ir.Constructor(name="Pair", output=0),
            "functions": ir.Function(name="Pair", output=0),
            "relations": ir.Relation(name="Pair"),
            "user_defined_primitives": ir.UserDefinedPrimitive(name="Pair", output=0, body=0),
        }
        for kind in (Oneof("eq", "Pair"), Oneof("primitive", ir.PrimitiveSortRef(name="Pair"))):
            for collection, declaration in colliding_declarations.items():
                with self.subTest(kind=kind.field, collection=collection):
                    with self.assertRaises(ValidationError) as raised:
                        validate(ir.Program(
                            sorts=[ir.Sort(kind=kind)],
                            nodes=[ir.Node(sort_id=0, kind=Oneof("var", "_0"))],
                            **{collection: [declaration]},
                        ))
                    self.assertEqual(
                        [v.proto.rule_id for v in raised.exception.violations],
                        ["program.disjoint_sort_and_callable_names"],
                    )

    def test_equality_sorts_and_unassigned_binding_nodes_are_valid_wire(self):
        program = ir.Program(
            sorts=[ir.Sort(kind=Oneof("eq", "Math"), doc="A nominal type")],
            nodes=[ir.Node(sort_id=0, kind=Oneof("binding", name)) for name in ("x", "λ")],
        )
        validate(program)
        self.assertFalse(program.commands)
        self.assertFalse(program.constructors)
        self.assertFalse(program.functions)
        self.assertFalse(program.relations)
        self.assertFalse(program.user_defined_primitives)
        self.assertEqual(ir.Program.from_binary(program.to_binary()), program)
        self.assertEqual(ir.Program.from_json(program.to_json()), program)
        self.assertFalse(hasattr(ir, "EqSort"))

    def test_flat_setup_collections_preserve_duplicates_and_sort_roots(self):
        for collection, declaration in (
            ("constructors", ir.Constructor(name="C", inputs=[0], output=0)),
            ("functions", ir.Function(name="f", inputs=[0], output=0)),
            ("relations", ir.Relation(name="R", inputs=[0])),
            ("user_defined_primitives", ir.UserDefinedPrimitive(
                name="p", inputs=[0], output=0, body=0,
            )),
        ):
            with self.subTest(collection=collection):
                program = ir.Program(
                    sorts=[ir.Sort(kind=Oneof("eq", "E"))],
                    nodes=[ir.Node(sort_id=0, kind=Oneof("var", "_0"))],
                    **{collection: [declaration, declaration]},
                )
                validate(program)
                for decoded in (
                    ir.Program.from_binary(program.to_binary()),
                    ir.Program.from_json(program.to_json()),
                ):
                    self.assertEqual(decoded, program)
                    self.assertEqual(len(getattr(decoded, collection)), 2)
                    self.assertEqual(getattr(decoded, collection)[0].inputs, [0])
                declaration.inputs[0] = 1
                with self.assertRaises(ValidationError):
                    validate(program)
                declaration.inputs[0] = 0
                if collection != "relations":
                    declaration.output = 1
                    with self.assertRaises(ValidationError):
                        validate(program)

    def test_global_lookup_and_lexical_variable_are_distinct(self):
        local = ir.Node(sort_id=0, kind=Oneof("var", "x"))
        global_ = ir.Node(sort_id=0, kind=Oneof("binding", "x"))
        for node in (local, global_):
            validate(node)
            self.assertEqual(ir.Node.from_binary(node.to_binary()), node)
        self.assertNotEqual(local, global_)
        self.assertNotEqual(local.to_binary(), global_.to_binary())

    def test_let_addresses_only_binding_nodes_and_requires_both_indices(self):
        nodes = [
            ir.Node(sort_id=0, kind=Oneof("binding", "x")),
            ir.Node(sort_id=0, kind=Oneof("primitive_value", ir.PrimitiveValue(value=Oneof("i64", 10)))),
        ]
        for binding, value, accepted in [(0, 1, True), (1, 0, False), (2, 1, False),
                                          (0, 2, False), (None, 1, False), (0, None, False)]:
            program = ir.Program(
                sorts=[ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64")))],
                nodes=nodes,
                commands=[ir.Command(kind=Oneof("let", ir.Let(binding=binding, value=value)))],
            )
            with self.subTest(binding=binding, value=value):
                if accepted:
                    validate(program)
                    self.assertEqual(ir.Program.from_binary(program.to_binary()), program)
                else:
                    with self.assertRaises(ValidationError):
                        validate(program)

    def test_global_lets_are_top_level_commands(self):
        program = ir.Program(
            sorts=[ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64")))],
            nodes=[
                ir.Node(sort_id=0, kind=Oneof("binding", "x")),
                ir.Node(sort_id=0, kind=Oneof("binding", "x")),
                ir.Node(sort_id=0, kind=Oneof("primitive_value", ir.PrimitiveValue(value=Oneof("i64", 10)))),
            ],
        )
        from_zero = ir.Command(kind=Oneof("let", ir.Let(binding=0, value=2)))
        program.commands = [from_zero]
        validate(program)
        # The input-history format can contain accepted attempts and retries.
        # The live engine checks duplicate assignments in preparation.
        program.commands.append(ir.Command(kind=Oneof("let", ir.Let(binding=1, value=2))))
        validate(program)
        for commands in (
            [ir.Command(kind=Oneof("seq", ir.Seq(commands=[from_zero])))],
            [ir.Command(kind=Oneof("loop", ir.Loop(body=[from_zero])))],
            [ir.Command(kind=Oneof("fail", from_zero))],
        ):
            with self.subTest(commands=commands):
                program.commands = commands
                with self.assertRaises(ValidationError):
                    validate(program)

    def test_open_signature_patterns_belong_only_to_builtin_catalog(self):
        with self.assertRaises(ValidationError):
            validate(ir.Program(sorts=[ir.Sort(kind=Oneof("var", 0))]))
        catalog = ir.BuiltinCatalog(
            sorts=[ir.Sort(kind=Oneof("var", 0))],
            primitives=[ir.Primitive(name="p", signature=ir.GenericSignature(
                type_param_count=1, inputs=[0], output=0,
            ))],
        )
        validate(catalog)
        self.assertEqual(ir.BuiltinCatalog.from_binary(catalog.to_binary()), catalog)

    def test_sort_kind_wire_tags_are_unchanged(self):
        # These existing tags already distinguish identical name spellings.
        cases = [
            (ir.Sort(kind=Oneof("eq", "Pair")), b"\x0a\x04Pair"),
            (ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64"))),
             b"\x12\x05\x0a\x03i64"),
            (ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Pair", args=[0, 0]))),
             b"\x12\x0a\x0a\x04Pair\x12\x02\x00\x00"),
        ]
        for sort, encoded in cases:
            with self.subTest(sort=sort):
                self.assertEqual(sort.to_binary(), encoded)
                self.assertEqual(ir.Sort.from_binary(encoded), sort)
                if sort.kind.field == "primitive":
                    fields = json.loads(sort.to_json())
                    self.assertEqual(fields["primitive"]["name"], sort.kind.value.name)
                    self.assertEqual(ir.Sort.from_json(sort.to_json()), sort)


if __name__ == "__main__":
    unittest.main()
