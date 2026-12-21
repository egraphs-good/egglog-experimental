# Ranked tree extraction

Choose `:extractor ranked-tree` on each command where you need alternatives
below the root. Omitting it preserves the usual extraction behavior.

```lisp
(datatype E (A :cost 2) (B :cost 2) (C :cost 3))
(datatype Root (Pair E E :cost 1))
(let $r (Pair (A) (B)))
(union $r (Pair (C) (C)))

(extract $r 2 :extractor ranked-tree)
(multi-extract 2 :dag $r $r :extractor ranked-tree)
```

Both commands put `(Pair (A) (B))` first. Its cost is 1 + 2 + 2 = 5.
The second tree, `(Pair (C) (C))`, costs 1 + 3 + 3 = 7. The `:dag`
printer can share the two occurrences of `(C)` and the repeated roots.
Charging a shared node only once would change the second score to 4
and reverse the order. Use `:extractor greedy-dag` for that heuristic.

## Which alternatives are returned?

Each child occurrence makes its own choice, even when several positions
refer to the same class. Each root gets up to the requested number of
distinct trees. A single best extraction takes the first such tree.
Equal costs break ties by constructor name, stored child values, then
child ranks in lexicographic order within a fixed graph.

The commands honor dynamic costs. The Rust function
`extract_ranked_variants` also accepts a custom marginal cost model.
Its combination must obey the `MonoidCost` laws, including monotonicity.
A reachable constructor cycle or container produces an error. Proof mode
and encoded constructor views are unsupported.

## Why a prefix suffices

For a limit of k, a child outside its first k choices has k distinct
earlier replacements. Holding the other positions fixed gives k distinct
parent trees, each cheaper or tied with an earlier rank vector. This
argument depends on independent occurrences. It can fail when shared
nodes are charged only once.

The heap starts with each productive row's all-zero rank vector. Each
other vector has one predecessor obtained by decrementing its first
nonzero rank. Advancing only through that position visits each vector
once. For wide rows, the scorer reuses the folds on either side of a
changed position. This works with associative operations such as maximum
that have no subtraction operation.
