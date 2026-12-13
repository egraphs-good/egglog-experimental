"""Arena references explicitly encode zero and reject missing fields."""

import json
import unittest

from protovalidate import ValidationError, validate

from gen.python.egglog.v1 import egglog_pb as ir


class ArenaIndexPresenceTests(unittest.TestCase):
    def test_required_indices_distinguish_explicit_zero_from_absence(self):
        cases = (
            (ir.Lambda, "body", {}),
            (ir.Rewrite, "lhs", {"rhs": 0}),
            (ir.Rewrite, "rhs", {"lhs": 0}),
            (ir.BiRewrite, "lhs", {"rhs": 0}),
            (ir.BiRewrite, "rhs", {"lhs": 0}),
            (ir.FuncSort, "result", {}),
            (ir.Constructor, "output", {"name": "C"}),
            (ir.Function, "output", {"name": "f"}),
            (ir.UserDefinedPrimitive, "output", {"name": "p", "body": 0}),
            (ir.ExtractedTerm, "term", {}),
            (ir.ColumnStats, "sort", {}),
        )
        for record, field, fields in cases:
            with self.subTest(record=record.__name__, field=field):
                omitted = record(**fields)
                explicit = record(**fields, **{field: 0})
                with self.assertRaises(ValidationError) as raised:
                    validate(record.from_binary(omitted.to_binary()))
                self.assertEqual(
                    [(v.proto.rule_id, v.proto.field.elements[0].field_name) for v in raised.exception.violations],
                    [("required", field)],
                )
                validate(explicit)
                self.assertNotEqual(explicit.to_binary(), omitted.to_binary())
                self.assertEqual(json.loads(explicit.to_json())[field], 0)
                for decoded in (record.from_binary(explicit.to_binary()), record.from_json(explicit.to_json())):
                    self.assertTrue(decoded.has_field(field))
                    self.assertEqual(getattr(decoded, field), 0)
