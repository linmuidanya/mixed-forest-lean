# Anti-Ramsey numbers of mixed linear forests

A Lean 4 formalization of the exact anti-Ramsey classification for mixed linear forests. It covers every finite list of path orders at least two with both parities, on every complete host with at least as many vertices as the forest. The verified Lean source archive contains only the formal development and proof documentation. The separately published manuscript PDF below is a working draft.

The entry point is [MixedForest/Main.lean](MixedForest/Main.lean).

```lean
theorem MixedForest.antiRamsey_mixed (n : Nat) (orders : List Nat)
    (h : MixedForest.IsMixed orders) (hn : orders.sum ≤ n) :
    EvenForest.antiRamsey n orders = MixedForest.mixedValue n orders
```

[Basic.lean](MixedForest/Basic.lean) preserves the original interface. [Interpretation.lean](MixedForest/Interpretation.lean) proves that its matching budget is the matching number and gives the formula with all hypotheses expanded. [DeletionFamily.lean](MixedForest/DeletionFamily.lean) proves the one-edge-deletion corollary. [FirstHosts.lean](MixedForest/FirstHosts.lean) addresses the first two host orders in the presence of an edge and at least two odd components.

## Manuscript working draft

[Download the 93-page AI-assisted working draft](Mixed-Linear-Forests-AI-Assisted-Working-Draft.pdf) (24 December 2026).

**Neither the manuscript nor the formalization has undergone human review.** This version is made available on the basis of the author’s confidence in the separate Lean 4 verification. A reviewed manuscript will be released after the author’s personal review. The machine-checked proof does not certify every passage of the manuscript exposition. The Lean source archive remains unchanged.

## Read the proof

- [Theorem and conventions](THEOREM.md) records the formula, its three branches and the meaning of a copy.
- [Coverage](COVERAGE.md) gives the domain of each intermediate result and the reduction to the last cycle configurations.
- [Proof map](BLUEPRINT.md) explains how the constructive proofs fit together and records the numerical correction to the two-attachment argument.
- [Dependencies and attribution](DEPENDENCIES.md) identifies the graph theorems proved in this package and those supplied by the pinned EvenForest package.
- [Verification](VERIFY.md) gives the clean-build procedure and checks.

## Rebuild

Install the official Lean toolchain pinned in [lean-toolchain](lean-toolchain). Lake fetches [EvenForest](https://github.com/linmuidanya/even-forest-lean/tree/350d369fad576b68750587638eb0abd7b0d176e2) on the first build. This is the only external package.

```sh
lake build
lake env lean Check.lean
lake env lean ProofTrace.lean > proof-trace.tsv
lake env leanchecker --fresh -v MixedForest
```

The main theorem does not require a manuscript, an external computation, a conjecture, or any theorem supplied by the caller. The original arithmetic tests are retained. [Examples.lean](MixedForest/Examples.lean) applies the proved classification directly to graph-coloring extrema.
