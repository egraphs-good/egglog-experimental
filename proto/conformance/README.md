# Constant-folding conformance

With matching runtime builds, the three examples execute through their actual frontends. The shared
runner compares public input history after the final Freeze against one reviewed
`constant-folding.expected.textproto`. Source's host submits Freeze separately;
Freeze is an observation command, not source syntax. Request batching can differ.
Python and Rust each expose one command function receiving an existing graph.
Their standalone entry points use ordinary graphs; the capture harness supplies
recording graphs and owns Freeze, snapshot inspection and history serialization.
The authoring statements are shared, without source rewriting or duplicate bodies.

Frontends may emit one expression record per use or reuse a record across
multiple argument positions, actions and commands. Each evaluated use has the
semantics of its own unfolded occurrence. To evaluate an expression once and
reuse its result, bind it with `Action.let` and read the local with `Node.var`.

`normalizer.py` sorts callable declarations by name and remaps sort and node
indices in first-use order, visiting call arguments left to right before their
parent. It accepts nominal and nullary primitive sorts, variable and binding
references, scalar values and first-order calls. Two nodes receive one
canonical index when their resolved sorts, selected arms, payloads and ordered
canonical child indices agree. This comparison preserves all IEEE-754 bits and
field presence and works directly on the DAG without unfolding it.
Callable parameter display names (`param_names`) are ignored. The normalizer
retains other declaration metadata and every authored command, fact, action,
proof request and extraction-root occurrence in order. A `Seq` retains its
own list of commands and lexical binder, even if a sibling sequence uses the
same variable syntax. Scope checking takes place at each use in the receiver.
Unanchored calls, forward expression edges and unsupported forms fail
explicitly. The generated schema descriptors supply the TextProto format.

Run the ordering and worked-fixture checks from the repository root:

```sh
make proto-gen
uv run --locked python -m unittest discover -s proto/conformance
```

The expected TextProto comes from the public histories recorded by the Source,
Python and typed Rust versions of the worked example. Each history contains 23
nodes. The 17-node canonical fixture shares the three `sum` references, the
two `i64(5)` leaves, and the repeated calls to `Num(a)`, `Num(b)` and `a + b`.
The worked-fixture tests also parse the raw request and response frames and
check their extraction and snapshot references.

The end-to-end check requires the matching Python and experimental integration
branches; the schema-only branch supports the normalizer tests on its own.

```sh
cargo run --manifest-path proto/conformance/rust/Cargo.toml \
  --bin constant-folding-example
cargo build --manifest-path proto/conformance/rust/Cargo.toml \
  --bin constant-folding-conformance
"$PYTHON" -B proto/conformance/run.py \
  --rust-binary "$RUST_BINARY" --output "$CAPTURE_DIRECTORY"
```

Supply the actual built binary and a disposable capture directory explicitly.
The integration runner never invokes Cargo or installs dependencies. Capture
files retain original wire bytes and readable views; they are not repaired inputs.
`--update-expected` intentionally updates the single expected file only after all
three real recorded Programs match. Ordinary test runs never update it.
