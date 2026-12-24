# Theorem 1.1 in the complete-graph model

Exact classification in the formal complete-graph coloring model.

## What is maximized?

An entry of `F : List Nat` is the number of vertices in one path. Each entry is at least two. There is an odd entry and an even entry. Repeated orders are allowed. The vertex set of the host is `Fin n`. An undirected edge is stored in increasing order and a coloring assigns a natural number to each such edge.

The definition `EvenForest.IsCopy F ps` requires the prescribed path lengths and no repeated vertex in the flattened paths. The edges used are the consecutive pairs inside each path, with no edge between components. A copy need not be induced. A rainbow copy has no repetition in the colors of its used edges. `EvenForest.UsesColors` counts the distinct colors of all edges of the complete host. The maximum in `EvenForest.antiRamsey` ranges over avoiding colorings. The bound on the finite scan of palette sizes follows from `EvenForest.colorCap`.

## Exact statement

```lean
import MixedForest

open EvenForest MixedForest

example (n : Nat) (F : List Nat) (h : IsMixed F) (hn : F.sum ≤ n) :
    antiRamsey n F = mixedValue n F :=
  antiRamsey_mixed n F h hn
```

Let $N$ be the sum of the entries and $h$ the matching number. In [Interpretation.lean](MixedForest/Interpretation.lean), `matchingNumber_realized` shows that every realization has a matching with $h=\sum_{k\in F}\lfloor k/2\rfloor$ edges and none larger. Put $b=h-2$, $B_b(n)=\binom n2-\binom{n-b}2=bn-\binom{b+1}2$, $\delta=\mathbf 1_{2\in F}$ and $\eta=\mathbf 1_{\text{exactly one even entry}}$.

| Host and components | Maximum avoiding value | Lean theorem in `MixedForest` |
|---|---|---|
| $2\notin F$, $n\ge N$ | $\max\{\binom{N-2}2+1, B_b(n)+1+\eta\}$ | `antiRamsey_mixed_no_edge` |
| $2\in F$, $n>N$ | $\max\{\binom{N-3}2+1, B_b(n)+1+\eta\}$ | `antiRamsey_mixed_edge` |
| $2\in F$, $n=N$ | $\binom{N-3}2+1+\mathbf 1_{3\notin F}$ | `antiRamsey_mixed_edge_spanning` |

The single theorem with the assumptions and right-hand side written out is `MixedForest.manuscript_classification`. The smaller theorem `MixedForest.mixedClassification` inhabits the exact original proposition `MixedForest.MixedClassification`.

[Lower.lean](MixedForest/Lower.lean) proves the lower bound by actual constructions. [Main.lean](MixedForest/Main.lean) also gives `mixed_extremal`, the existence of an avoiding coloring with exactly the displayed value, and `mixed_forcing`, existence of a rainbow copy in every coloring with more colors. These conclusions apply at every admissible host, including integral ties of the two bounds.

## Deleting one edge

[DeletionFamily.lean](MixedForest/DeletionFamily.lean) proves $\operatorname{ex}(n,F^-)=\operatorname{AR}(n,F)-1$ for $n\ge N+\delta$. A deleted edge may leave one or two isolated vertices. The definition `HasEdgeDeletion` retains them. For the additional assertion with $2\in F$ and at least two odd components, [FirstHosts.lean](MixedForest/FirstHosts.lean) proves $\operatorname{ex}(N,F^-)=\binom{N-3}2$ and $\operatorname{AR}(N+1,F)=\binom{N-3}2+1$. The spanning avoiding value exceeds $\operatorname{ex}(N,F^-)+1$ by one precisely when there is no triple in this subrange.

[Examples.lean](MixedForest/Examples.lean) includes $F=2P_5\sqcup P_2$. The two anti-Ramsey values for $n=12,13$ are $38,37$. The deletion extremum is $36$ at both hosts.
