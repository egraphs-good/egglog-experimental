# Constant folding: Egglog source and protobuf

This example folds `2 + 3`, records its value, and subsumes the original
addition row. It checks the result, extracts its best term, and freezes the graph.

The messages below are fixtures for the revised schema. The conformance check
compares recorded inputs from [text](../conformance/constant-folding.egg),
[Python](../conformance/constant_folding.py), and
[Rust](../conformance/rust/constant_folding.rs) against the
[expected Program](../conformance/constant-folding.expected.textproto) after
ordering-only normalization. Running those frontends requires matching
integration builds.

```egglog
(datatype Math
  (Num i64)
  (Add Math Math))
(function value (Math) i64 :no-merge)
(let sum (Add (Num 2) (Num 3)))
(rule ((= e (Add (Num a) (Num b))))
      ((union e (Num (+ a b)))
       (set (value e) (+ a b))
       (subsume (Add (Num a) (Num b))))
      :name "fold")
(run 1)
(check (= sum (Num 5)) (= (value sum) 5))
(extract sum 1)
```

## Requests

Create a graph whose cost sort is i64 and receive a handle. Arena indices are
local to each message, and every expression names its sort explicitly.

```textproto
sorts { primitive { name: "i64" } }
options { cost_sort: 0 seminaive: true }
threads: 1
```

```textproto
egraph_id: 1
threads: 1
```

Submit the Program. The rule is registered by `AddRules` before its named Run.

```textproto
egraph_id: 1
program {
  nodes { sort_id: 0 var: "e" }
  nodes { sort_id: 1 var: "a" }
  nodes { sort_id: 1 var: "b" }
  nodes { sort_id: 0 call { func: "Num" args: 1 } }
  nodes { sort_id: 0 call { func: "Num" args: 2 } }
  nodes { sort_id: 0 call { func: "Add" args: 3 args: 4 } }
  nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 1 args: 2 } }
  nodes { sort_id: 0 call { func: "Num" args: 6 } }
  nodes { sort_id: 0 binding: "sum" }
  nodes { sort_id: 1 primitive_value { i64: 2 } }
  nodes { sort_id: 0 call { func: "Num" args: 9 } }
  nodes { sort_id: 1 primitive_value { i64: 3 } }
  nodes { sort_id: 0 call { func: "Num" args: 11 } }
  nodes { sort_id: 0 call { func: "Add" args: 10 args: 12 } }
  nodes { sort_id: 1 primitive_value { i64: 5 } }
  nodes { sort_id: 0 call { func: "Num" args: 14 } }
  nodes { sort_id: 1 call { func: "value" args: 8 } }
  sorts { eq: "Math" }
  sorts { primitive { name: "i64" } }
  constructors { name: "Add" inputs: 0 inputs: 0 }
  constructors { name: "Num" inputs: 1 }
  functions { name: "value" inputs: 0 output: 1 }
  commands { let { binding: 8 value: 13 } }
  commands { add_rules { rules { rule { actions { union { lhs: 0 rhs: 7 } } actions { set { target { func: "value" args: 0 } value: 6 } } actions { subsume { func: "Add" args: 3 args: 4 } } query { eq { lhs: 0 rhs: 5 } } } name: "fold" eval_mode: RULE_EVAL_MODE_SEMINAIVE } } }
  commands { run { rulesets { name: "" } } }
  commands { check { facts { eq { lhs: 8 rhs: 15 } } facts { eq { lhs: 16 rhs: 14 } } } }
  commands { extract { roots: 8 variants: 1 extractor: EXTRACTOR_TREE } }
}
```

Send Freeze separately as a host observation.

```textproto
egraph_id: 1
program { commands { freeze {} } }
```

## Response stream

One round updates the graph without establishing saturation. Check succeeds
without an output.

```textproto
output { outputs { run { updated: true } location { path: 2 } } }
```

Extraction returns `(Num 5)` at cost 2.

```textproto
output {
  nodes { sort_id: 0 primitive_value { i64: 5 } }
  nodes { sort_id: 1 call { func: "Num" args: 0 } }
  nodes { sort_id: 0 primitive_value { i64: 2 } }
  sorts { primitive { name: "i64" } }
  sorts { eq: "Math" }
  outputs {
    extraction { roots { variants { term: 1 cost: 2 } } }
    location { path: 4 }
  }
}
```

Freeze returns a reconstruction Program. This graph is grounded, so action-local
lets can name its representatives. Union recreates the alternative for the
result class. Set restores the function row, Subsume marks the addition, and
Command.let restores the global slot. Ungrounded classes use Action.fresh.

```textproto
output {
  outputs {
    location { path: 0 }
    snapshot {
      options { cost_sort: 1 seminaive: true }
      program {
        nodes { sort_id: 0 var: "e" }
        nodes { sort_id: 1 var: "a" }
        nodes { sort_id: 1 var: "b" }
        nodes { sort_id: 0 call { func: "Num" args: 1 } }
        nodes { sort_id: 0 call { func: "Num" args: 2 } }
        nodes { sort_id: 0 call { func: "Add" args: 3 args: 4 } }
        nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 1 args: 2 } }
        nodes { sort_id: 0 call { func: "Num" args: 6 } }
        nodes { sort_id: 0 binding: "sum" }
        nodes { sort_id: 1 primitive_value { i64: 2 } }
        nodes { sort_id: 0 call { func: "Num" args: 9 } }
        nodes { sort_id: 1 primitive_value { i64: 3 } }
        nodes { sort_id: 0 call { func: "Num" args: 11 } }
        nodes { sort_id: 1 primitive_value { i64: 5 } }
        nodes { sort_id: 0 call { func: "Num" args: 13 } }
        nodes { sort_id: 0 var: "left" }
        nodes { sort_id: 0 var: "right" }
        nodes { sort_id: 0 var: "result" }
        nodes { sort_id: 0 call { func: "Add" args: 15 args: 16 } }
        sorts { eq: "Math" }
        sorts { primitive { name: "i64" } }
        constructors { name: "Add" inputs: 0 inputs: 0 }
        constructors { name: "Num" inputs: 1 }
        functions { name: "value" inputs: 0 output: 1 }
        commands { add_rules { rules { rule { actions { union { lhs: 0 rhs: 7 } } actions { set { target { func: "value" args: 0 } value: 6 } } actions { subsume { func: "Add" args: 3 args: 4 } } query { eq { lhs: 0 rhs: 5 } } } name: "fold" eval_mode: RULE_EVAL_MODE_SEMINAIVE } } }
        commands { action { let { name: "left" value: 10 } } }
        commands { action { let { name: "right" value: 12 } } }
        commands { action { let { name: "result" value: 14 } } }
        commands { action { union { lhs: 17 rhs: 18 } } }
        commands { action { set { target { func: "value" args: 17 } value: 13 } } }
        commands { action { subsume { func: "Add" args: 15 args: 16 } } }
        commands { let { binding: 8 value: 17 } }
      }
    }
  }
}
```

Each successful submission ends with an empty completion frame.

```textproto
output {}
```

## Error context

Install the following source, then run `reject` in a later Program.

```egglog
(datatype Math (Num i64) (Add Math Math))
(ruleset reject)
(rule ((Num 5)) ((panic "example error"))
      :ruleset reject :name "reject-five")
(Num 5)
```

The terminal error carries a compact Program with the offending stored rule.

```textproto
error {
  code: ERROR_CODE_RUNTIME_FAILURE
  message: "Panic: example error"
  context {
    nodes { sort_id: 1 primitive_value { i64: 5 } }
    nodes { sort_id: 0 call { func: "Num" args: 0 } }
    sorts { eq: "Math" }
    sorts { primitive { name: "i64" } }
    constructors { name: "Num" inputs: 1 }
    commands {
      add_rules {
        name: "reject"
        rules {
          rule { query { expr: 1 } actions { panic: "example error" } }
          name: "reject-five"
          eval_mode: RULE_EVAL_MODE_SEMINAIVE
        }
      }
    }
  }
  location { path: 0 }
  site { path: 5 path: 0 path: 21 path: 2 path: 0 path: 1 path: 3 path: 0 }
}
```

`location` identifies the submitted Run. `site.path` selects
`context.commands[0].add_rules.rules[0].rule.actions[0]` inside the returned
Program.
