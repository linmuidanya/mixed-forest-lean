# Theorem coverage

Let $N=\sum_{k\in F} k$ count vertices, $h=\sum_{k\in F}\lfloor k/2\rfloor$, $b=h-2$ and $B_b(n)=bn-\binom{b+1}{2}$. Put $\delta=1$ when a component has order two and $\eta=1$ when there is just one even component. The value for $n\ge N+\delta$ is

$$
\max\{\binom{N-2-\delta}{2}+1, B_b(n)+1+\eta\}.
$$

For $n=N$ with $\delta=1$ the value is $\binom{N-3}{2}+1+\mathbf 1_{3\notin F}$. All equalities below concern the actual anti-Ramsey maximum defined in EvenForest.

| Result | Domain | Lean proof |
|---|---|---|
| Classification | Every mixed forest, every $n\ge N$ | [mixedClassification, antiRamsey_mixed](MixedForest/Main.lean) |
| Maximum avoiding and first forcing counts | Every such $F,n$, with an attaining coloring and a copy in every coloring above the maximum | [mixed_extremal, mixed_forcing](MixedForest/Main.lean) |
| No $P_2$ | All $n\ge N$ | [antiRamsey_mixed_no_edge](MixedForest/Main.lean) |
| At least one $P_2$ | All $n>N$ and the separate endpoint $n=N$ | [antiRamsey_mixed_edge, antiRamsey_mixed_edge_spanning](MixedForest/Main.lean) |
| Matching number and expanded formula | Every realization of a pattern, then every mixed list on an admissible host | [matchingNumber_realized, matchingNumber, manuscript_classification](MixedForest/Interpretation.lean) |
| One edge deleted | $\operatorname{ex}(n,F^-)=\operatorname{AR}(n,F)-1$ for $n\ge N+\delta$ | [deletionTuran_mixed](MixedForest/DeletionFamily.lean) |
| First two hosts | $2\in F$ and at least two odd components, $n=N,N+1$ | [firstNonspanning, deletionTuran_spanning, spanningDifference](MixedForest/FirstHosts.lean) |
| Four or more longer odd paths | All hosts without a component of order two, allowing any number of triples and even components | [noPairFromFour](MixedForest/FinalWindows.lean) |
| Seven or more longer odd paths | All hosts without a component of order two, allowing any number of triples and even components | [noPairMany](MixedForest/ManyOdds.lean) |
| Lower bound | All $n\ge N$ for every mixed forest | [classification_lower](MixedForest/Lower.lean) |
| Equality on large hosts | Every mixed forest with $n\ge64N^2$ | [largeHostClassification](MixedForest/LargeHost.lean) |
| Initial host interval | $4n+p\le 5N$. Without an edge $p=6,9$ for even, odd $N$ respectively. With an edge $p=14,11$ respectively. | [initialClassification](MixedForest/Initial.lean) |
| All spanning hosts | $n=N$, including the exception when an edge occurs without a triple | [spanningClassification](MixedForest/Small34.lean) |
| Two shortest paths without an edge | $P_3\sqcup P_4$, all $n\ge 7$ | [tripleFourClassification](MixedForest/Small34.lean) |
| Spanning equality with an edge | Every mixed forest with $2\in F$ and $n=N$ | [spanningWithPair, spanningPairClassification](MixedForest/SixFinish.lean) |
| Two components, one a single edge | $F=P_{2s+1}\sqcup P_2$,  $s\ge1$, $n\ge 2s+4$ plus the spanning theorem at $n=2s+3$ | [singleEdgeNonspanning](MixedForest/LargeHost.lean) |
| One odd component with at least one edge | Every host $n\ge N$, all even lengths and either even flag | [oneOddWithPair](MixedForest/OneOdd.lean) |
| All triple restorations without an edge | $J$ mixed and edge-free, every $n\ge |J|+3$, using the two smaller host equations for $J$ | [restoreTriple](MixedForest/RestoreTriple.lean) |
| Any positive number of triples and one four-vertex path | All hosts, all permutations via perm_ar and perm_value | [triplesFour](MixedForest/RestoreTriple.lean) |
| Triples with one independent edge | Every $k\ge 1$ and $n\ge 3k+2$ | [triplesOnePair](MixedForest/ShortOne.lean) |
| All short paths | Every list containing both 2 and 3 and no other orders, all hosts | [shortClassification](MixedForest/ManyShort.lean) |
| Budget two | Every admissible host | [twoBudget](MixedForest/Short.lean) |
| All odd components are triples, no edge component | All hosts, any positive number of even components of orders at least four | [allTriples](MixedForest/TripleBase.lean) |
| Reduction without edges | Any number of triples, conditional only on the triple-free cases with the same count of longer odd paths | [reduceTriples](MixedForest/TripleBase.lean) |
| Triple and edge transfer | For $P_3 \sqcup J$ written as `3::J`, with $J$ mixed and containing an edge, given the formula for $J$ at all smaller admissible hosts. Requires $q(J)\ge3$ or $h(J)\ge8$ or $q(J)=2,\ h(J)\ge6$. | [restoreWithPair](MixedForest/ReducedBand.lean) |
| Two odd paths with an edge and a triple | Every host if $h\ge9$ | [twoOddTripleNine](MixedForest/ReducedBand.lean) |
| Edge with at most one odd path longer than three | Every host if $h\ge q+7$ | [edgeAtMostOneLong](MixedForest/ReducedBand.lean) |
| Edge with at least three longer odd paths | Reduction to the same number of longer odd paths without triples and the same difference $h-q$ | [reduceWithEdge](MixedForest/ReducedBand.lean) |
| Larger hosts without $P_2$ | Once the statement holds for $N\le n$ with $B_b(n-1)+\eta<\binom{N-2}2$, it holds at all hosts for this list without $P_3$. | [noPairPropagation](MixedForest/OneLater.lean) |
| Larger hosts with $P_2$ | For $q\ge2$ with no triple, or $q=2$ and $h\ge5$, the nonspanning statement reduces to $N<n$ with $B_b(n-1)+\eta<\binom{N-3}2$. | [pairPropagation](MixedForest/PairLater.lean) |
| Reduction of even blocks | When there are at least three even components, concatenate all except one into a second even path while retaining a genuine edge if present. | [reduceEvens, regroupValue](MixedForest/Regroup.lean) |
| Internal cycles in the finite transition | Every mixed list of orders at least four. A counterexample has internal circumference between $2b+2$ and $2b+q+1=N-3$ in a tight representative. Both flags are included. | [exactCycleExclusion, NoPairCase.window](MixedForest/FiniteCorridor.lean) |
| One odd component | Every host, all even orders and multiplicities, including literal edge components | [oneOddClassification](MixedForest/FirstOdd.lean) |
| At most one longer odd component without an edge | All hosts, with any number of triples and any positive number of even components | [noPairAtMostOneLong](MixedForest/FirstOdd.lean) |
| Exactly two odd components and an edge | Every host, any additional even orders and multiplicities, including triples among the odd components | [twoOddWithPair](MixedForest/TinySix.lean) |
| Arbitrary triple restoration with an edge | Every mixed $J$ containing an edge, given its formula on smaller hosts. The resulting induction preserves $h-q$ and removes every triple when a longer odd component is present. | [restoreAtEdge, pairInduction](MixedForest/FewTriples.lean) |
| At most two longer odd components and an edge | All hosts with any number of triples and any additional even components, in both even-component regimes | [atMostTwoLongWithPair](MixedForest/FewTriples.lean) |

## Closing the upper bound

[BadCase](MixedForest/BadCase.lean) proves that the classification is equivalent to the nonexistence of a minimal counterexample. Here $N$ is the order, $q$ the number of odd components, $h$ the matching budget, $b=h-2$, $B_b$ the split count and $\eta$ the indicator of a unique even component. Every minimal counterexample must have at most two even components, a component of order at least four and
$N<n<64N^2$, $5N<4n+\operatorname{initialPrice}(F)$. The following necessary conditions are kernel-checked.

* Without an edge there is no triple, and $B_b(n-1)+\eta<\binom{N-2}2$. [Critical.shortWindow](MixedForest/FiniteCorridor.lean) excludes the entire exact-cycle case. [Critical.atLeastTwoLong](MixedForest/FirstOdd.lean) forces at least two odd components of order at least five.
* [Critical.edgeFree](MixedForest/PairBoundary.lean) shows that a minimal counterexample cannot contain a component of order two. This uses induction on smaller mixed forests, including cases without an edge.

More precisely, [classification_iff_short_window](MixedForest/PairBoundary.lean) proves an equivalence with excluding `ShortWindow` for $q\ge2$ and at most two even components. The remaining cycles have lengths $2b+2$ through $2b+q+1=N-3$. The induction in [criticalExists](MixedForest/BadCase.lean) provides the smaller forest formulas. It minimizes the host order, then the forest order, then the number of components.

For $q\ge7$, [NoPairCase.cheap](MixedForest/SpareNeighbor.lean) excludes every cut of size $b$ whose exterior has at most $\max(8q+5,5(n-b)/4)$ edges. [NoPairCase.packTest](MixedForest/SpareNeighbor.lean) excludes every cut satisfying the simultaneous inequalities in [OuterGates](MixedForest/Dock.lean). Both results require at most two even components and the no-edge, no-triple transition hypotheses. They construct genuine starts in a common representative and discharge the matching problem for the original lengths. [ShortWindow.integerStrip](MixedForest/Strip.lean) shows that for $q\ge 7$ any remaining obstruction gives a system of integer inequalities in [Strip](MixedForest/Strip.lean). The two comparison bounds come from a single legal cut in a single representative. [ShortWindow.bounded](MixedForest/StripRays.lean) excludes both unbounded ranges. [Strip.checkedBetween](MixedForest/ContactTest.lean) and [certifiedRows](MixedForest/ManyOdds.lean) discharge the remaining integer inequalities on $7\le q<40$, $2q\le b<8q$. Finally [classification_iff_small_window](MixedForest/ManyOdds.lean) reduces the entire classification to shorter cycles with $2\le q\le6$.

For $2\le q\le 6$, [Scene.boundedHost](MixedForest/WideLinks.lean) eliminates $b\ge64$ analytically. [smallBands](MixedForest/FinalWindows.lean) checks the remaining costs at the actual integer host sizes by reduction in the Lean kernel. [Scene.rotation](MixedForest/AlternatingMarks.lean) handles the alternating configurations that pass the cost tests and have three marked openings.

[classification_iff_last](MixedForest/FinalWindows.lean) reduces the whole classification to excluding `LastScene`. This is a case with no edge or triple, two or three odd components, at most two even components, $2q\le b\le13$, $p=b$ or $p=b+1$, and $2b+2\le c\le2b+q+1$. It also has all the geometric and minimization conditions of `Scene`. This is a necessary condition on a potential minimal counterexample. It does not assert existence.

[classification_iff_equal](MixedForest/OnePuncture.lean) further excludes $p=b+1$. Only the contact equality $p=b$ remains in that window.

[classification_iff_roof](MixedForest/Roof.lean) eliminates the shortest circumference in the equality case. The equivalent assertion at this step is `RoofExclusion`, where $p=b$, $q=2$ or $3$, and the cycle length is $2b+3$ or $2b+4$. The latter length requires $q=3$. [Roof.prices](MixedForest/Roof.lean) checks the applicable row-cost inequalities.

[Roof.roomy](MixedForest/RoofPrice.lean) supplies the estimates for simultaneous assignments. [Roof.pick](MixedForest/PickMarks.lean) selects the marked set. [ChoiceRoof.noDepth](MixedForest/RimLink.lean) removes the possibility of a deep vertex, and [ChoiceRoof.impossible, roofExclusion](MixedForest/ThirdLeg.lean) finish the remaining three-gap configuration. Composing the reverse implication of `classification_iff_roof` with `roofExclusion` proves the general equality in [Main.lean](MixedForest/Main.lean). The parameters of the last window impose no condition on the final theorem.

`MixedForest.Checks` gives arithmetic examples. The finite inequalities in the proof use Lean kernel reduction over domains established by the graph-theoretic reductions. [Examples.lean](MixedForest/Examples.lean) separately checks 15 anti-Ramsey instances and two deletion extrema.
