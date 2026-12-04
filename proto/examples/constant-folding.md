# Constant folding from source to protobuf

This program folds `2 + 3`, records the value and subsumes the original
addition row. The frames below come from the earlier Text adapter capture,
with its row addresses migrated to the current call-node indices. Recapture
with the matching runtime is pending. Command locations are relative to the
request that produced each response.

The [text](../conformance/constant-folding.egg),
[Python](../conformance/constant_folding.py) and
[Rust](../conformance/rust/constant_folding.rs) frontends recorded equivalent
inputs. The [conformance fixture](../conformance/constant-folding.expected.textproto)
is the normalized migrated history, with the separate Freeze request included.

## Source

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

## Requests and responses

### create.request

```textproto
sorts { primitive { name: "i64" } }
options { cost_sort: 0 seminaive: true }
threads: 1
record_history: true
```

### create.response

```textproto
egraph_id: 1
threads: 1
```

### run-00.request

```textproto
egraph_id: 1
program {
  nodes { sort_id: 1 primitive_value { i64: 2 } }
  nodes { sort_id: 0 call { func: "Num" args: 0 } }
  nodes { sort_id: 1 primitive_value { i64: 3 } }
  nodes { sort_id: 0 call { func: "Num" args: 2 } }
  nodes { sort_id: 0 call { func: "Add" args: 1 args: 3 } }
  nodes { sort_id: 0 binding: "sum" }
  nodes { sort_id: 0 var: "e" }
  nodes { sort_id: 1 var: "a" }
  nodes { sort_id: 0 call { func: "Num" args: 7 } }
  nodes { sort_id: 1 var: "b" }
  nodes { sort_id: 0 call { func: "Num" args: 9 } }
  nodes { sort_id: 0 call { func: "Add" args: 8 args: 10 } }
  nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 7 args: 9 } }
  nodes { sort_id: 0 call { func: "Num" args: 12 } }
  nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 7 args: 9 } }
  nodes { sort_id: 0 call { func: "Num" args: 7 } }
  nodes { sort_id: 0 call { func: "Num" args: 9 } }
  nodes { sort_id: 0 binding: "sum" }
  nodes { sort_id: 1 primitive_value { i64: 5 } }
  nodes { sort_id: 0 call { func: "Num" args: 18 } }
  nodes { sort_id: 1 call { func: "value" args: 17 } }
  nodes { sort_id: 1 primitive_value { i64: 5 } }
  nodes { sort_id: 0 binding: "sum" }
  nodes { sort_id: 1 call { func: "value" args: 6 } }
  nodes { sort_id: 0 call { func: "Add" args: 15 args: 16 } }
  sorts { eq: "Math" }
  sorts { primitive { name: "i64" } }
  constructors { name: "Num" inputs: 1 }
  constructors { name: "Add" inputs: 0 inputs: 0 }
  commands { let { binding: 5 value: 4 } }
  commands {
    add_rules {
      rules {
        rule {
          actions { union { lhs: 6 rhs: 13 } }
          actions { set { target: 23 value: 14 } }
          actions { subsume: 24 }
          query { eq { lhs: 6 rhs: 11 } }
        }
        name: "fold"
        eval_mode: RULE_EVAL_MODE_SEMINAIVE
      }
    }
  }
  commands { run { rulesets { name: "" } } }
  commands { check { facts { eq { lhs: 17 rhs: 19 } } facts { eq { lhs: 20 rhs: 21 } } } }
  commands { extract { roots: 22 variants: 1 extractor: EXTRACTOR_TREE } }
  functions { name: "value" inputs: 0 output: 1 }
}
```

### run-00.response-00

```textproto
output {
  outputs { run { updated: true } location { path: 2 } }
}
```

### run-00.response-01

```textproto
output {
  nodes { sort_id: 0 primitive_value { i64: 5 } }
  nodes { sort_id: 1 call { func: "Num" args: 0 } }
  nodes { sort_id: 0 primitive_value { i64: 2 } }
  sorts { primitive { name: "i64" } }
  sorts { eq: "Math" }
  outputs { extraction { roots { variants { term: 1 cost: 2 } } } location { path: 4 } }
}
```

### run-00.response-02

```textproto
output {
}
```

### freeze.request

```textproto
egraph_id: 1
program {
  commands { freeze { } }
}
```

### freeze.response-00

The prototype allocates a fresh anchor for every class, including the
grounded classes in this snapshot. Allocating anchors before inserting rows
lets the same procedure restore cyclic and empty classes without choosing
finite representatives.

```textproto
output {
  outputs {
    snapshot {
      options { cost_sort: 1 seminaive: true }
      program {
        nodes { sort_id: 0 binding: "sum" }
        nodes { sort_id: 0 var: "__snapshot_class_0" }
        nodes { sort_id: 0 var: "__snapshot_class_1" }
        nodes { sort_id: 0 var: "__snapshot_class_2" }
        nodes { sort_id: 1 primitive_value { i64: 2 } }
        nodes { sort_id: 0 call { func: "Num" args: 4 } }
        nodes { sort_id: 1 primitive_value { i64: 3 } }
        nodes { sort_id: 0 call { func: "Num" args: 6 } }
        nodes { sort_id: 1 primitive_value { i64: 5 } }
        nodes { sort_id: 0 call { func: "Num" args: 8 } }
        nodes { sort_id: 0 call { func: "Add" args: 1 args: 2 } }
        nodes { sort_id: 0 var: "e" }
        nodes { sort_id: 1 var: "a" }
        nodes { sort_id: 0 call { func: "Num" args: 12 } }
        nodes { sort_id: 1 var: "b" }
        nodes { sort_id: 0 call { func: "Num" args: 14 } }
        nodes { sort_id: 0 call { func: "Add" args: 13 args: 15 } }
        nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 12 args: 14 } }
        nodes { sort_id: 0 call { func: "Num" args: 17 } }
        nodes { sort_id: 1 call { func: "egglog.core.i64.add" args: 12 args: 14 } }
        nodes { sort_id: 0 call { func: "Num" args: 12 } }
        nodes { sort_id: 0 call { func: "Num" args: 14 } }
        nodes { sort_id: 1 call { func: "value" args: 11 } }
        nodes { sort_id: 0 call { func: "Add" args: 20 args: 21 } }
        nodes { sort_id: 1 call { func: "value" args: 3 } }
        sorts { eq: "Math" }
        sorts { primitive { name: "i64" } }
        constructors { name: "Num" inputs: 1 }
        constructors { name: "Add" inputs: 0 inputs: 0 }
        commands {
          add_rules {
            rules {
              rule {
                actions { union { lhs: 11 rhs: 18 } }
                actions { set { target: 22 value: 19 } }
                actions { subsume: 23 }
                query { eq { lhs: 11 rhs: 16 } }
              }
              name: "fold"
              eval_mode: RULE_EVAL_MODE_SEMINAIVE
            }
          }
        }
        commands { action { fresh { name: "__snapshot_class_0" sort_id: 0 } } }
        commands { action { fresh { name: "__snapshot_class_1" sort_id: 0 } } }
        commands { action { fresh { name: "__snapshot_class_2" sort_id: 0 } } }
        commands { action { union { lhs: 1 rhs: 5 } } }
        commands { action { union { lhs: 2 rhs: 7 } } }
        commands { action { union { lhs: 3 rhs: 9 } } }
        commands { action { union { lhs: 3 rhs: 10 } } }
        commands { action { set { target: 24 value: 8 } } }
        commands { action { subsume: 10 } }
        commands { let { binding: 0 value: 3 } }
        functions { name: "value" inputs: 0 output: 1 }
      }
    }
    location { path: 0 }
  }
}
```

### freeze.response-01

```textproto
output {
}
```

The original live run extracted `Num(5)` at cost 2. Replaying its Freeze Program
on a fresh compatible graph preserved that result, the value table and the
subsumed `Add` row on the same logical class.

## Error from a rule registered in an earlier request

```egglog
(datatype Math (Num i64) (Add Math Math))
(ruleset reject)
(rule ((Num 5)) ((panic "example error"))
      :ruleset reject :name "reject-five")
(Num 5)
```

The next request runs `reject`. Its error frame names the original rule and carries an occurrence path into the compact context.

```textproto
egraph_id: 1
program {
  commands { run { rulesets { name: "reject" } } }
}
```

```textproto
error {
  code: ERROR_CODE_RUNTIME_FAILURE
  message: "Panic: example error"
  context {
    nodes { sort_id: 0 primitive_value { i64: 5 } }
    nodes { sort_id: 1 call { func: "Num" args: 0 } }
    sorts { primitive { name: "i64" } }
    sorts { eq: "Math" }
    constructors { name: "Num" inputs: 0 output: 1 }
    commands {
      add_rules {
        name: "reject"
        rules {
          rule { actions { panic: "example error" } query { expr: 1 } }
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
