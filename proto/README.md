# Protobuf IR draft

This directory proposes a typed, language-neutral Egglog interface for text,
Python, Rust and other frontends. It is an unpublished draft for design review;
the wire format may change.

[egglog.proto](egglog/v1/egglog.proto) is the reference: its comments and validation
annotations define the contract. This overview explains the model. Execution
prototypes live in matching integration branches. This PR contains the schema,
generation tooling, wire validation and conformance fixtures.

[Worked example: constant folding](examples/constant-folding.md) shows Egglog
source and complete request, extraction, Freeze and error fixtures.

## Programs, definitions and execution

A `Program` contains expression and sort arenas, declarations and ordered commands.
Arena indices are local to the owning message;
references from an earlier request cannot be reused without importing them.

| Record | Purpose |
| --- | --- |
| `Sort`, `Node` | Explicit types and shared expression graphs |
| `Constructor`, `Function`, `Relation`, `UserDefinedPrimitive` | Immutable callable definitions in separate Program collections |
| `Rule`, `Ruleset`, `AddRules` | Immutable inline rule collections and ordered registration in named sets |
| `Command`, `Action`, `Seq`, `Loop` | Ordered execution, scoped sequences and repeated command bodies |
| `BuiltinCatalog` | Backend-provided primitive sorts and signatures |
| `EGraphSnapshot` | Logical creation options and a reconstruction Program |

Declarations establish the vocabulary for the whole Program. They are installed
before commands, without executing their bodies. Nested command lists do not
install declarations.
`constructors`, `functions`, `relations` and `user_defined_primitives` share one
callable namespace. Their field order does not determine installation order.
Input `Sort.eq` entries establish nominal equality sorts. A nominal sort can
be resupplied in a later Program. Each concrete sort arena contains one entry
per resolved sort.
Primitive-sort references resolve against the backend catalog.
Recursive references between definitions are resolved during linking. Commands
say what executes and in what order; unused arena nodes do not execute.
Declaration timing between operations can be expressed using separate Programs.

Definitions have canonical names and exact signatures. A later Program can use
an installed definition without resending it. Compatible resubmission retains
the installed definition. Conflicting resubmission fails. Callables cannot
share names with nominal or primitive sorts. Global bindings have their own
namespace.

Semantic identifiers are nonempty Egglog atoms. They cannot start with `:` or
`@`, contain Unicode whitespace, parentheses, a semicolon, or a double quote,
or be a decimal number or one of `_`, `true`, `false`, `NaN`, `inf`, and `-inf`.
Dots and Unicode letters are allowed. Documented default selectors accept the
empty string. Table aliases and diagnostic labels are free-form strings.

Callable inputs are ordered sort indices. The optional `param_names` list
provides display names for those positions. A nonempty list must name every
fixed input with distinct, nonempty strings. For catalog primitives, the
list covers fixed inputs and leaves the repeated part of a variadic
signature unnamed. Calls stay positional. Frontends can use the names to
offer keyword arguments or generate signatures. Keyword and default
resolution happens before a call is encoded. Parameter names do not affect
definition identity or call compatibility. The handle retains the first
accepted list, including an empty one. Freeze exports that list.

A frontend can explicitly choose an Egglog declaration name. That exact name
identifies the declaration.

`Node.var` is local to its query, command list, rule firing or deferred-code
binder. `Node.binding` reads a global of the expected sort. The same spelling
can appear in both. A global is assigned once by a top-level `Command.let`.
The initializer can read preceding locals, and its target becomes available
only if initialization succeeds. A second assignment or a reachable read
of an unassigned or incorrectly typed global rejects preparation before
execution. Unused binding nodes have no effect. Rule actions capture global
reads in the query. Declaration bodies, including function merges and
computed primitives, use their parameters. Native Egglog also allows some
of these bodies to read globals directly. To translate such a declaration
to the portable IR, pass the global value as a call argument or capture it
in a partial application. For mutable state,
use a zero-argument function with a merge policy such as `:merge new`.

`AddRules{name,rules}` adds membership at its position in the command stream.
Re-adding the same structural rule to the same set has no effect. The order of
first registration determines the order within the set.

```text
Program(commands=[AddRules("opt", [fold_zero]), Run([name("opt")]),
                  AddRules("opt", [fold_constants]),
                  Run([name("opt"), ruleset(Ruleset([cleanup]))])])
```

The last Run selects both named rules and the inline cleanup rule. Inline
collections support one-shot schedules without publishing a name. The empty
name selects the default set. Unknown names select no rules. Rule preparation
checks all definitions, including literals in zero-iteration loop bodies.
`AddRules` is a top-level command. An empty addition can establish a named
set without adding rules. A Run inside a loop can select a registered name
or carry an inline ruleset. Membership is additive.

Rule content and incremental state are independent of collection names.
A Run selects shared rule content once, even when several selections include
it. Labels and documentation are diagnostic metadata. `RuleBody.query`
conjoins facts, and `RuleBody.actions` executes in order.

## Typed expression graphs

Each required arena reference carries explicit presence, including index zero.
Older frames that omitted a required index of zero fail validation. Producers
should regenerate their SDK and explicitly set those references. Keep one entry
per distinct sort and place expression children before their parent, even in
deferred code. The adapter verifies node bounds in nested commands. Indices support sharing within a message and require no shared
memory between frontend and backend. Calls name one exact definition; the IR
does not perform overload selection or implicit conversion. Frontends resolve
surface syntax such as `+` and retain their own language presentation mappings.

`GetBuiltins` returns the configured backend's graph-independent catalog.
Programs, snapshots and history do not include builtin descriptions. The catalog
supports offline authoring and binding generation, but does not ship primitive
implementations or codecs.

`PrimitiveSortRef` names a primitive sort and its type arguments: `i64`,
`Vec<i64>` or `Map<String, Math>`. Function types use structural `FuncSort` values.
Generic signatures specify a parameter count, fixed inputs, output and an
optional repeating argument pattern. Actual calls are concrete. Native
primitive-specific applicability checks remain necessary even when the
structural signature matches.

`PrimitiveValue` stores exact scalar, container and function data. Custom values
carry opaque bytes and explicit child references. Computation uses `Call` or
intrinsic `Apply{function,args}`. There is no public application primitive;
frontends can wrap Apply in deferred code for first-class callbacks.
Container variants enumerate formed value representations. Frontends must
handle each variant they support explicitly. In evaluated inputs, each of the
six container variants produces the same value as its corresponding builtin
construction over the same children in the same order. Each map key evaluates
before its value. The Maybe variant is an egglog-experimental extension. The
wire preserves all IEEE-754 bits. Egglog value equality identifies different
NaN payloads and the two signed zeroes.

Node sharing compresses the wire representation. Each evaluated use behaves
like its own copy of the subtree, including reads, effects and failures.
Use `Action.let` with `Node.var` to evaluate once and reuse the value. Set,
Delete, Subsume, SetCost and GetCost address a `Node.call` by its index. The
address node has the callable's result sort, including Unit for a relation.
Set, Delete, Subsume and GetCost evaluate the address arguments left-to-right
without evaluating the call itself. Set then evaluates the value. Subsume
marks an existing row or inserts it with subsumed status on a missing key.
SetCost evaluates the arguments, ensures the constructor row, then evaluates the
cost. In a query, GetCost is a pattern over assigned costs. It can bind key
variables; an absent annotation contributes no match. The five former inline
Call fields have reserved wire tags. Queries retain the order and duplicates of authored
`Fact` occurrences. An equality fact tests two operands. `Action.union`
merges two values of the same nominal equality sort.

`Action.let` binds a value locally and `Action.fresh` allocates a new empty
class of a specified equality sort. They introduce immutable lexical names
for the rest of the command list or rule firing. Each loop iteration starts
with a new binder. Nested command lists have their own binder, while `Fail`
uses the surrounding binder. `Command.let` can assign a local value to a
global binding. A local expires with its scope. The allocated class and any
rows referencing it can survive.

## Results and observations

`RunProgram` streams output frames followed by completion, or a terminal error.
Output frames own their node/sort arenas. An escaping error may include a compact
`Program` containing the offending rule, command or definition and its reachable
nodes, sorts and user declarations. `ErrorSite.path` locates an authored construct
within that returned Program; optional `node_id` identifies the failing expression.
The context preserves shared syntax and local references. The executing `CommandLocation` refers to
the current request independently of code installed by an earlier request.
Frontends own source mapping and render this context without evaluating it.
Query no-match and failures consumed by `Fail` do not produce terminal errors.
Malformed inputs and failures without authored context retain code and message.
Completed outputs and effects remain visible if a later operation fails.
Preparation checks precede execution; execution is not an atomic transaction.

`Run` performs one round. `Loop` repeats commands until an iteration can stop,
its `until` query matches, or its optional maximum is reached. `Seq` executes
its nested list once, from left to right, with its own action-local and local
scheduler binder. Its child indices appear in command locations. Iteration
coordinates come only from enclosing loops. Completed top-level Run, Loop
and Seq commands emit one aggregate `RunResult{updated,can_stop}`. Nested
controls contribute to that result. Seq aggregates child progress like one
loop iteration. Outer scheduler names remain visible inside a Seq or loop
body. Rebinding a visible name fails. Local scheduler names expire at the
end of the Seq or loop iteration. Empty Seq reports no change and permits
stopping. A child failure leaves completed effects in place and stops the list.
Detailed diagnostics are opt-in format-tagged bytes; backend profiling and query
plans are not a second portable report model.

Table declarations can provide a reflective `table_name` string, including the
empty string. If absent, the callable name supplies the reflective name. Calls
continue to use the callable name. Regenerate clients that used the former alias
oneof. The old fallback field has been removed.

Extraction returns finite representatives. `GetTableRows`, `GetTableSizes` and
`GetTableStats` return structured observations. A table cell without a finite
representative is explicitly unavailable rather than a fabricated expression.
`Freeze` preserves the complete logical graph instead. `KeepBest` retains
assigned globals and their available constructor representatives alongside
the selected rows. The requested cost model ranks the selected table cells.
Globals outside that selection keep an ordinary representative where one
exists, and an assigned empty class remains bound.

Stored constructor cost annotations have a creation-selected type C. Registered
extraction models can return a separate result type D. Model implementations
and ordering remain outside the protocol; requests select a registered model.

Proof responses include a result-local arena of directed normalized rules.
A proof step references its rule by index. Its premises align with the
normalized rule's query order, including facts introduced for nested calls.
A bidirectional rewrite contributes each used direction separately. The arena
can also contain generated native rules with no authored counterpart. Labels
are optional. The rules reference the enclosing response's node and sort
arenas. Full checking can also depend on host semantics and declarations.

## Logical state and input history

`Freeze` returns `EGraphSnapshot{options,program}`. The Program includes
installed user declarations and nominal sorts, actions reconstructing the
logical graph, and current named rulesets. The snapshot begins by allocating
one typed `Action.fresh` anchor for every canonical
class, including grounded, cyclic, empty, and unreferenced classes. The complete
allocation prefix precedes row restoration. Each row can then refer to its input
and output classes without selecting representatives or sorting rows by class
dependencies. Assign globals in their original assignment order after the
allocation prefix and before restoring rows. Constructor results are unioned
with the designated classes, and function rows use Set. Restore costs and
subsumption after insertion. Finally, emit `AddRules` for the saved rulesets.
Backend-only sorts, private witnesses, and registration caches do not appear
as user state.

Reconstruction on a fresh compatible engine uses all snapshot logical options,
including `execution_mode` and `seminaive`, with `cost_sort` remapped into the
creation sort arena, then executes the Program. Builtin catalogs, primitive
implementations and custom codecs must be compatible. Resources such as thread
count are chosen by the receiver. Scheduler instances, incremental cursors,
reports and caches are not restored: this is logical state, not a checkpoint.

Input recording is separately enabled at creation. `GetHistory` returns one
accumulated Program of accepted inputs, including inputs that later failed during
execution. It omits outcomes and validation-rejected inputs. An accepted failed
initializer and its retry can both appear, so a log that includes a failure
need not replay as one Program. Declaration metadata is cumulative. Ordered
AddRules commands record membership changes and named runs retain their
references. Each request's action locals remain distinct when inputs are
combined. Clones retain their prefix and then diverge; destroying a handle
releases its history.
Saved source is an on-demand rendering of this input history. Restoring a prior
graph uses its recorded prefix, omitting abandoned branches. Push/pop remain
frontend scope operations, not Program commands.

## Prototype integrations

The execution prototypes use an in-process `protobuf::Engine`, a text
Source producer and renderer, and higher-level Python and Rust APIs. The
service manages graph handles independently of the transport. Clone and Destroy support frontend push/pop by retaining or discarding a
handle. The text frontend submits the Programs on each side of a push or
pop separately, so declarations between the boundaries are installed on the
selected handle. A scope inside one Program could not reproduce that timing
because all declarations are installed before its first command. Host
and transport failures surface separately from the terminal Error frames for
submitted commands.

The default single-result tree extractor breaks equal-cost ties in native
best-term order. Multi-variant tree extraction and named host cost models
use variant order, so their first term can differ when costs tie.

The Text adapter lowers each `for` to an inline `Run`. Repeated identical
bodies share their semi-naive progress in the wire engine, as they did with
the old named lowering. In native Egglog, the macro creates a separate rule
for each occurrence. For example, two identical `for` bodies that each add
one to a counter starting at zero give two natively and one through the wire
engine.

Builtin and provider-registered primitive sorts use the same catalog. Receivers
still need matching codecs to interpret exact payloads and follow their child
references. Ordered declarations, replace/clear ruleset operations, functional
graph navigation and separately versioned packages are outside this revision.

[Three-frontend conformance](conformance/README.md) uses integrations built
against this schema. The matching native prototype executes and replays
normal-mode Freeze, including snapshots containing fresh allocation. Freeze
returns `RUNTIME_FAILURE` in the term-encoding, proof and proof-testing
modes. Restoration in those modes requires native support for scoped actions
and private witnesses. Exporting proof results
with rules relies on a native core API that exposes the exact normalized
rule used for each justification. That API was exercised with a local core
patch.

## Generated messages and checks

Generated Python messages use `protobuf-py`; Rust uses `prost` in the
`egglog-proto` crate. Message sources are ignored build outputs under
`gen/python` and `gen/rust`; package manifests, root modules and licenses remain
versioned. Building the Python SDK from Git requires the Buf CLI; its PEP 517
backend installs the pinned Python plugin and regenerates from the schema and
`buf.lock`, without the Rust plugin. Wheels and source distributions include
those generated modules; building a wheel from a source distribution does not
run Buf. Run `make proto-gen` before building the Rust SDK. No gRPC transport is
generated or required. Consumers must
select matching schema revisions: the `egglog.v1` package name is not a version
handshake in raw bytes.

CEL annotations check directly expressible constraints. Normative comments
cover remaining typing, binding, effect and graph obligations. CEL budget
exhaustion on a large input is inconclusive; implementations may use equivalent
scalable checks.

With Buf, uv and Rust/Cargo installed, regenerate and check from the repository
root:

```sh
cargo install --locked protoc-gen-prost --version 0.5.0
make proto-gen
make proto-lint
make proto-test
uv run --locked python -m unittest discover -s proto/conformance
```

Build the Python SDK alone with `uv build gen/python`; only Buf is an external
codegen prerequisite. `make proto-gen` regenerates both SDKs.

`make proto-test` regenerates its inputs before validating wire/CEL behavior;
it does not execute Egglog or independently check proofs. `make proto-clean`
removes generated sources while preserving the package scaffolding. The protobuf
CI job generates from a fresh checkout, runs validation tests and compiles the
Rust SDK, tests the conformance fixtures, builds the Python wheel and runs the
example below with that wheel.

A wire-validation example with the Python SDK installed:

```sh
python - <<'PY'
from egglog_proto.egglog.v1 import egglog_pb as ir
from protobuf import Oneof
from protovalidate import validate

program = ir.Program(
    sorts=[ir.Sort(kind=Oneof("primitive", ir.PrimitiveSortRef(name="i64")))],
    nodes=[ir.Node(sort_id=0, kind=Oneof("primitive_value",
        ir.PrimitiveValue(value=Oneof("i64", 42))))],
)
validate(program)
assert ir.Program.from_binary(program.to_binary()) == program
PY
```

With no commands, this example requests no evaluation.

Imported `buf.validate` sources are pinned in `buf.lock`. Copyright 2023–2026 Buf
Technologies, Inc.; [Apache-2.0](LICENSE.protovalidate).
