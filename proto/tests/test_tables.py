"""Table observation wire shapes, not table installation or execution."""

import json
import unittest

from protobuf import Oneof
from protovalidate import ValidationError, validate

from gen.python.egglog.v1 import egglog_pb as ir


def table_response(rows):
    """Own both response arenas and the required output locations."""
    return ir.RunProgramOutput(
        sorts=[
            ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Unit"))),
            ir.Sort(kind=Oneof("eq", "E")),
        ],
        nodes=[ir.Node(sort_id=0, kind=Oneof(
            "primitive_value", ir.PrimitiveValue(value=Oneof("unit", ir.Unit()))
        ))],
        outputs=[ir.CommandOutput(
            kind=Oneof("table_rows", ir.TableRows(table="f", rows=rows)),
            location=ir.CommandLocation(path=[0]),
        )],
    )


class TableSchemaTests(unittest.TestCase):
    def test_reflective_prefix_is_optional_table_metadata_including_empty(self):
        for table_type, callable_name in (
            (ir.Constructor, "C"),
            (ir.Function, "f"),
            (ir.Relation, "R"),
        ):
            fields = {} if table_type is ir.Relation else {"output": 0}
            for prefix in (None, "", callable_name, "free-form alias"):
                table = table_type(name=callable_name, table_name=prefix, **fields)
                validate(table)
                for decoded in (
                    table_type.from_binary(table.to_binary()),
                    table_type.from_json(table.to_json()),
                ):
                    self.assertEqual(decoded, table)
                    self.assertEqual(decoded.has_field("table_name"), prefix is not None)
                    if prefix is not None:
                        self.assertEqual(decoded.table_name, prefix)
        with self.assertRaises(TypeError):
            ir.UserDefinedPrimitive(name="p", body=0, table_name="")

    def test_internal_parent_is_not_public_sort_metadata(self):
        sort = ir.Sort(kind=Oneof("eq", "S"))
        validate(sort)
        self.assertEqual(ir.Sort.from_binary(sort.to_binary()), sort)
        with self.assertRaises(TypeError):
            ir.Sort(kind=Oneof("eq", "S"), uf_parent="Pending")

    def test_hidden_is_owned_by_constructor_or_function(self):
        for table in (
            ir.Constructor(name="C", output=0, hidden=True),
            ir.Function(name="f", output=0, hidden=True),
        ):
            validate(table)
            self.assertTrue(type(table).from_binary(table.to_binary()).hidden)
            self.assertTrue(type(table).from_json(table.to_json()).hidden)
        for message in (ir.Relation, ir.Sort, ir.UserDefinedPrimitive):
            with self.subTest(message=message), self.assertRaises(TypeError):
                message(hidden=True)

    def test_limit_presence_distinguishes_all_zero_and_positive(self):
        for limit, encoded in (
            (None, "4a030a0143"),
            (0, "4a050a01431000"),
            (1, "4a050a01431001"),
            (2**64 - 1, "4a0e0a014310ffffffffffffffffff01"),
        ):
            with self.subTest(limit=limit):
                command = ir.Command(kind=Oneof(
                    "table_rows", ir.GetTableRows(table="C", max_rows=limit)
                ))
                validate(command)
                self.assertEqual(command.to_binary(), bytes.fromhex(encoded))
                for decoded in (
                    ir.Command.from_binary(command.to_binary()),
                    ir.Command.from_json(command.to_json()),
                ):
                    self.assertEqual(decoded, command)
                    table_rows = decoded.kind.value
                    self.assertEqual(table_rows.has_field("max_rows"), limit is not None)
                    self.assertEqual(table_rows.max_rows, 0 if limit is None else limit)
                payload = json.loads(command.to_json())["tableRows"]
                if limit is None:
                    self.assertNotIn("maxRows", payload)
                else:
                    self.assertEqual(int(payload["maxRows"]), limit)

    def test_each_cell_arm_preserves_index_zero(self):
        for name, encoded in (("term", b"\x08\x00"), ("unavailable_sort", b"\x10\x00")):
            with self.subTest(name=name):
                cell = ir.TableCell(kind=Oneof(name, 0))
                validate(cell)
                self.assertEqual(cell.to_binary(), encoded)
                self.assertEqual(ir.TableCell.from_binary(encoded), cell)
                validate(table_response([ir.FunctionRow(args=[cell], output=cell)]))

    def test_mixed_cells_preserve_positions_multiplicity_and_subsumption(self):
        available = ir.TableCell(kind=Oneof("term", 0))
        unavailable = ir.TableCell(kind=Oneof("unavailable_sort", 1))
        response = table_response([
            ir.FunctionRow(args=[available, unavailable, available], output=unavailable, subsumed=True),
            ir.FunctionRow(
                args=[available, unavailable, available],
                output=ir.TableCell(kind=Oneof("term", 1)),
            ),
        ])
        response.nodes.append(ir.Node(sort_id=1, kind=Oneof("call", ir.Call(func="C"))))
        validate(response)
        for decoded in (
            ir.RunProgramOutput.from_binary(response.to_binary()),
            ir.RunProgramOutput.from_json(response.to_json()),
        ):
            self.assertEqual(decoded, response)
            self.assertEqual(decoded.outputs[0].kind.value.rows[0].args, [available, unavailable, available])
            self.assertTrue(decoded.outputs[0].kind.value.rows[0].subsumed)

    def test_cell_kind_and_row_output_are_required(self):
        valid = ir.TableCell(kind=Oneof("term", 0))
        for row in (
            ir.FunctionRow(args=[ir.TableCell()], output=valid),
            ir.FunctionRow(args=[valid], output=ir.TableCell()),
            ir.FunctionRow(args=[valid]),
        ):
            with self.subTest(row=row), self.assertRaises(ValidationError):
                validate(table_response([row]))

    def test_argument_and_output_references_use_the_correct_arena(self):
        valid = ir.TableCell(kind=Oneof("term", 0))
        for name, index in (("term", 1), ("unavailable_sort", 2)):
            invalid = ir.TableCell(kind=Oneof(name, index))
            for row in (
                ir.FunctionRow(args=[invalid], output=valid),
                ir.FunctionRow(args=[valid], output=invalid),
            ):
                with self.subTest(name=name, row=row), self.assertRaises(ValidationError):
                    validate(table_response([row]))

    def test_unavailable_sort_still_must_be_closed(self):
        response = table_response([ir.FunctionRow(output=ir.TableCell(kind=Oneof("unavailable_sort", 1)))])
        response.sorts[1] = ir.Sort(kind=Oneof("var", 0))
        with self.assertRaises(ValidationError):
            validate(response)

    def test_empty_selected_rows_need_no_cell_nodes(self):
        response = table_response([])
        response.nodes.clear()
        response.sorts.clear()
        validate(response)
        self.assertEqual(ir.RunProgramOutput.from_binary(response.to_binary()), response)

    def test_shared_bounds_rule_still_checks_table_statistics(self):
        response = table_response([])
        response.outputs.append(ir.CommandOutput(
            kind=Oneof("table_stats", ir.TableStatsResult(stats=[
                ir.TableStats(table="f", columns=[ir.ColumnStats(sort=1)])
            ])),
            location=ir.CommandLocation(path=[1]),
        ))
        validate(response)
        response.outputs[1].kind.value.stats[0].columns[0].sort = 2
        with self.assertRaises(ValidationError):
            validate(response)


if __name__ == "__main__":
    unittest.main()
