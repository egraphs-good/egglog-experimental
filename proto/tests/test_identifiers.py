"""Cross-runtime Egglog identifier fixtures for all semantic name roles."""

import json
import unittest
from pathlib import Path

from protobuf import Oneof
from protovalidate import ValidationError, validate

from gen.python.egglog.v1 import egglog_pb as ir


class IdentifierSchemaTests(unittest.TestCase):
    def test_semantic_name_roles_share_the_identifier_predicate(self):
        cases = json.loads(Path(__file__).with_name("identifier_cases.json").read_text())
        roles = (
            ("Sort.eq", lambda name: ir.Sort(kind=Oneof("eq", name)), False),
            ("PrimitiveSortRef.name", lambda name: ir.PrimitiveSortRef(name=name), False),
            ("Node.var", lambda name: ir.Node(sort_id=0, kind=Oneof("var", name)), False),
            ("Node.binding", lambda name: ir.Node(sort_id=0, kind=Oneof("binding", name)), False),
            ("Call.func", lambda name: ir.Call(func=name), False),
            ("Fresh.name", lambda name: ir.Fresh(name=name, sort_id=0), False),
            ("ActionLet.name", lambda name: ir.ActionLet(name=name, value=0), False),
            ("Constructor.name", lambda name: ir.Constructor(name=name, output=0), False),
            ("Function.name", lambda name: ir.Function(name=name, output=0), False),
            ("Relation.name", lambda name: ir.Relation(name=name), False),
            ("UserDefinedPrimitive.name", lambda name: ir.UserDefinedPrimitive(name=name, output=0, body=0), False),
            ("PrimitiveSort.name", lambda name: ir.PrimitiveSort(name=name), False),
            ("Primitive.name", lambda name: ir.Primitive(name=name, signature=ir.GenericSignature(output=0)), False),
            ("AddRules.name", lambda name: ir.AddRules(name=name), True),
            ("RulesetSelection.name", lambda name: ir.RulesetSelection(kind=Oneof("name", name)), True),
            ("ProveExists.constructor", lambda name: ir.ProveExists(constructor=name), False),
            ("Run.scheduler", lambda name: ir.Run(scheduler=name), True),
            ("BindScheduler.name", lambda name: ir.BindScheduler(name=name, back_off=ir.BackOff()), False),
            ("KeepBest.cost_model", lambda name: ir.KeepBest(tables=["valid"], extractor=ir.Extractor.TREE, cost_model=name), True),
            ("KeepBest.tables", lambda name: ir.KeepBest(tables=[name], extractor=ir.Extractor.TREE), False),
            ("Extract.cost_model", lambda name: ir.Extract(roots=[0], variants=1, extractor=ir.Extractor.TREE, cost_model=name), True),
            ("GetTableRows.table", lambda name: ir.GetTableRows(table=name), False),
            ("GetTableSizes.tables", lambda name: ir.GetTableSizes(tables=[name]), False),
            ("GetTableStats.tables", lambda name: ir.GetTableStats(tables=[name]), False),
            ("Explain.groups", lambda name: ir.Explain(groups=[name]), True),
        )
        for role, make, allows_default in roles:
            for category, names in cases.items():
                for name in names:
                    expected = category == "valid" or (category == "default_only" and allows_default)
                    with self.subTest(role=role, name=name):
                        message = make(name)
                        if expected:
                            validate(message)
                        else:
                            with self.assertRaises(ValidationError) as raised:
                                validate(message)
                            self.assertEqual(
                                [v.proto.rule_id for v in raised.exception.violations], ["egglog.identifier"]
                            )

    def test_catalog_sort_names_cannot_collide_with_primitive_names(self):
        catalog = ir.BuiltinCatalog(
            sorts=[ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="Type")))],
            primitive_sorts=[ir.PrimitiveSort(name="Type")],
            primitives=[ir.Primitive(name="call", signature=ir.GenericSignature(output=0))],
        )
        validate(catalog)
        catalog.primitives[0].name = "Type"
        with self.assertRaises(ValidationError):
            validate(catalog)
