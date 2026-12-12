# egglog-experimental

This repo implements several experimental extensions to the core [`egglog`](https://github.com/egraphs-good/egglog).
Currently, this can be thought of as a standard library to `egglog`.

The [test documentation](tests/README.md) describes the Herbie rewrite workloads and their origin.

You can use the egglog [Zulip](https://egraphs.zulipchat.com/#narrow/stream/375765-egglog) to ask questions and suggest improvements to this repo.

## Trying it out

The easiest way to try out `egglog-experimental` is to use the [web demo](https://egraphs-good.github.io/egglog-demo), which builds on top of latest egglog-experimental.

To install egglog-experimental binary locally, you need to install `cargo` and run

```
git clone git@github.com:egraphs-good/egglog-experimental.git
cargo install --path=egglog-experimental
```

To use it in a Rust project, you can add it as a dependency in a `Cargo.toml` file.

```
egglog-experimental = "3.0"
```

## Editor support

For egglog-experimental syntax support, use the [Egglog language server and VS Code extension](https://github.com/egraphs-good/egglog-language-server). Install it from the [VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=egraphs-good.egglog) or [Open VSX](https://open-vsx.org/extension/egraphs-good/egglog).
With `egglog.executablePath` empty, the extension prefers `egglog-experimental` on `PATH`.

## Documentation

Check out the crate documentation (built locally) for the current list of implemented extensions, API details, and demo links.
Releases are coordinated with compatible releases of egglog.
