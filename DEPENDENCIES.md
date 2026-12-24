# Dependencies and attribution

The formal proof is organized by edge components, triples, host size and the circumference of a representative.

## Results used by the classification

The only external package is [EvenForest](https://github.com/linmuidanya/even-forest-lean/tree/350d369fad576b68750587638eb0abd7b0d176e2) at `350d369fad576b68750587638eb0abd7b0d176e2`. The package contains Lean proofs, including its own inputs. The [upstream proof ledger](https://github.com/linmuidanya/even-forest-lean/blob/350d369fad576b68750587638eb0abd7b0d176e2/COVERAGE.md) gives its published sources and the [upstream statement](https://github.com/linmuidanya/even-forest-lean/blob/350d369fad576b68750587638eb0abd7b0d176e2/THEOREM.md) describes the graph model. Both packages are built from source and covered by the same dependency audit.

In the following table, E denotes a declaration in `EvenForest` and M denotes one in `MixedForest`. Some inputs are used through intermediate results. The list gives the proved form needed here. It does not assert the full generality of each cited paper.

| Mathematical source | Form used | Proof in the two packages |
|---|---|---|
| Wang, *Anti-Ramsey Numbers of Disjoint Even-Order Paths*, Theorem 1.1 | At least two even paths, total order $2m$, $n\ge 2m$. A literal edge uses the matching value including its separate spanning cases. | E `antiRamsey_even_linear_forest`, `antiRamsey_has_isolated_edge`, `antiRamsey_no_isolated_edge` in `Main.lean` |
| Fujita–Kaneko–Schiermeyer–Suzuki and Haas–Young, matching formulas | Spanning and nonspanning matchings with at least two edges | E `antiRamsey_matching`, `matchingSpanning`, `matchingNonspanning` in `Prelim.lean`, using the `FKSS` and `HY` proofs |
| Wang, *Anti-Ramsey Numbers of $kP_3\cup tP_2$*, Theorem 1.1 | $k,t\ge1$ and $n\ge3k+2t$, including equality | M `batchClassification`, `shortClassification` in [ManyShort](MixedForest/ManyShort.lean), with [ShortOne](MixedForest/ShortOne.lean) for one edge |
| [Yuan, Theorem 1](https://arxiv.org/abs/2102.00807v3) | The even path of order at least six and the odd path upper bound from order five, for every host admitting the path | E `yuanEvenPath` in `Appendix.lean`, M `oddPathUpper` in [OddPath](MixedForest/OddPath.lean) |
| [Bialostocki–Gilboa–Roditty, Propositions 3.2–3.3](https://arxiv.org/abs/1310.4330) | The required upper bounds for $P_4$ and $P_3\sqcup P_2$ at orders at least five | M `shortFour`, `shortPair` in [Short](MixedForest/Short.lean) |
| [Edmonds, matroid intersection](https://doi.org/10.1016/S0167-5060(08)70817-3) | The graphic and color-partition instance, including connectivity and crossing-color control | E `partitionFormula`, `tightPartition` in `Bounds.lean`, used in [PartWindow](MixedForest/PartWindow.lean) and [WindowPart](MixedForest/WindowPart.lean) |
| [Erdős–Gallai](https://doi.org/10.1007/BF02024498) | Edge estimates from bounds on path and cycle orders | E `egPathBound`, `egCycleBound` in `Bounds.lean` |
| [Kopylov](https://www.mathnet.ru/eng/dan40958) and the saturation argument presented by [Luo](https://arxiv.org/abs/1701.07472) | Two-connected circumference estimate, long path with prescribed ends, surviving clique and deletion costs | E `kopylovPathCycle` in `Vines.lean`, `kopylovCore`, `kopylovPeel` and `kopylovCycle` in `Bounds.lean` |
| [Balister–Győri–Lehel–Schelp](https://www.sciencedirect.com/science/article/pii/S0012365X07006723) | Connected graph without a prescribed long path | E `connectedPathBound`, derived in `Bounds.lean` by adding a universal vertex and applying the proved cycle bound |
| [Ore](https://doi.org/10.2307/2308928), [Bondy–Chvátal](https://doi.org/10.1016/0012-365X(76)90078-9), [Chvátal](https://doi.org/10.1016/0095-8956(72)90020-2) | Hamiltonicity, closure and degree-sequence obstructions | E `ore`, M `closureDegree`, `pathClosure`, `cycleObstruction` in [Closure](MixedForest/Closure.lean), [PathClosed](MixedForest/PathClosed.lean) and [DegreeCycle](MixedForest/DegreeCycle.lean) |
| [Dirac](https://doi.org/10.1112/plms/s3-2.1.69) | Minimum-degree path bound in a connected graph, cycle bound in a two-connected graph | M `diracPath`, `circumferenceMin` in [BridgePaths](MixedForest/BridgePaths.lean) and [LateCycle](MixedForest/LateCycle.lean) |
| [Hall](https://doi.org/10.1112/jlms/s1-10.37.26) and Tutte, *The factorization of linear graphs* (1947) | Distinct representatives and the obstruction to perfect matching needed for the placement problem | E `hall`, M `matchBarrier` in [MatchBarrier](MixedForest/MatchBarrier.lean). The latter uses edge-maximality and counts the components needed for the contradiction. |

The lower constructions follow [Fang–Győri–Lu–Xiao, Proposition 1](https://arxiv.org/abs/1908.04129) and [Xie–Yuan, Figure 1 and Theorem 1.7](https://arxiv.org/abs/2003.07541). The extra spanning color uses the triangle construction of [Fujita–Kaneko–Schiermeyer–Suzuki](https://doi.org/10.37236/140). See M `classification_lower` and [Lower.lean](MixedForest/Lower.lean). These are proved constructions. The earlier *Few Odd Components* notes and the examples of Jie and Jin supply no assumed graph result.

## What the audit checks

[ProofTrace.lean](ProofTrace.lean) starts at `MixedForest.antiRamsey_mixed` and visits referenced project declarations in their types and proof terms. It follows both packages, including declarations with generated or private names. It omits the implementation of Lean itself. The report is an index of constants, not a count of distinct mathematical lemmas. It is narrower than the audit of all declarations in [Check.lean](Check.lean). The matching interpretation, the deletion corollary and examples depend on the main development and are checked separately from its trace.

Each local induction receives the needed smaller cases from a proved induction or minimality argument. In particular, [criticalExists](MixedForest/BadCase.lean) constructs all three smaller-case hypotheses from the negation of the full statement. [Main.lean](MixedForest/Main.lean) discharges the last obstruction with [roofExclusion](MixedForest/ThirdLeg.lean). The arithmetic tables are equalities reduced in Lean's kernel. Neither a table of answers nor a separately asserted graph theorem enters the environment as an axiom.
