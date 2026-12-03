# Constant-folding conformance

With matching runtime builds, the three examples execute through their actual frontends. The shared
runner compares public input history after the final Freeze against one reviewed
`constant-folding.expected.textproto`. Source's host submits Freeze separately;
Freeze is an observation command, not source syntax. Request batching can differ.
Python and Rust each expose one command function receiving an existing graph.
Their standalone entry points use ordinary graphs; the capture harness supplies
recording graphs and owns Freeze, snapshot inspection and history serialization.
The authoring statements are shared, without source rewriting or duplicate bodies.

Python's expression writer reuses nodes by `Ref` identity. The typed Rust
packer reuses expression nodes by `(Record key, binder)`. Reusing an expression
can therefore share a node, while separately constructing two syntactically
identical calls produces two records. Pretty-printing can introduce common
subexpressions for readability independently of wire sharing.

`normalizer.py` sorts callable declarations by name and remaps sort and node
indices in first-use order, visiting call arguments left to right before their
parent. Its supported inputs have nominal or nullary primitive sorts and
first-order expressions. It interns exact immutable scalar leaves by resolved
sort, selected value arm and payload, including field presence and all IEEE-754
bits. It ignores callable parameter display names (`param_names`). All other
metadata, binding and variable records, call sharing, command order and every
fact, action and extraction-root occurrence survive. Even two identical calls to
an arithmetic builtin keep their separate records. Unanchored calls, forward
expression edges and unsupported forms fail explicitly. The generated schema
descriptors supply the TextProto format.

Run the ordering and worked-fixture checks from the repository root:

```sh
make proto-gen
uv run --locked python -m unittest discover -s proto/conformance
```

The expected TextProto comes from the public histories recorded by the Source,
Python and typed Rust versions of the worked example. Each history contains 23
nodes. The two `i64(5)` leaves used by the final check share a single canonical
node, yielding the 22-node fixture. The worked-fixture tests also parse the raw
request and response frames and check their extraction and snapshot references.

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
