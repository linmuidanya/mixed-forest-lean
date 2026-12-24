import MixedForest.Alternating

/-! # Counting the degree classes of a nontraceable graph -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W : VSet n} {i j : Nat}

theorem diff_in (S A : VSet n) : inside (diffV S A) S := fun _ h => h.1

theorem cutApart (S A : VSet n) : apart A (diffV S A) := fun _ h h' => h'.2 h

theorem eqOfCard (h : inside A B) (hA : card B ≤ card A) : A=B := by
  funext x
  exact propext ⟨h _,fun hx => Classical.byContradiction fun hn =>
    Nat.not_lt_of_ge hA (cardStrict h hx hn)⟩

theorem monoCount (h : subgraph G H) (S : VSet n) : countIn G S ≤ countIn H S :=
  monoSize fun _ he => ⟨h _ he.1,he.2⟩

theorem equalityCount (h : subgraph G H) (he : countIn H S ≤ countIn G S)
    (hx : S x) (hy : S y) (ha : adj H x y) : adj G x y := by
  obtain ⟨e,hf,ht⟩ := indAdj.mpr ⟨ha,hx,hy⟩
  by_cases h' : induced G S e
  · exact ⟨e,hf,h'.1⟩
  exact (Nat.not_lt_of_ge he (sizeStrict
    (fun _ hg => ⟨h _ hg.1,hg.2⟩) ht h')).elim

theorem cliqueOfEdges (hh : chooseTwo (card A) ≤ countIn G A) : clique G A := by
  rw [←cliqueCount] at hh
  intro e he
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_ge hh (sizeStrict (G:=induced G A)
    (fun _ h => h.2) he (fun h => hn h.1))

theorem adjClique (h : clique G A) (hx : A x) (hy : A y) (hne : x ≠ y) :
    adj G x y := by
  obtain ⟨e,he⟩ := getEdge hne
  refine ⟨e,he,h _ ?_⟩
  unfold endsIn
  rcases pairVertices he with h|h <;> grind

theorem noEdges (he : countIn G S=0) (hx : S x) (hy : S y) : ¬adj G x y := by
  intro h
  obtain ⟨e,_,hf⟩ := indAdj.mpr ⟨h,hx,hy⟩
  have hh : 0 < countIn G S := List.length_pos_of_mem ((memEdges _).mpr hf)
  omega

theorem someEdge (he : 0 < countIn G S) : ∃ x y, S x ∧ S y ∧ adj G x y := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp he)
  have hf : induced G S e := (memEdges _).mp he
  exact ⟨_,_,hf.2.1,hf.2.2,edgeAdj hf.1⟩

theorem priceAtEquality (ha : inside A S) (hd : ∀ x, A x → degreeIn G S x ≤ k)
    (he : chooseTwo (card (diffV S A)) + k*card A ≤ countIn G S) :
    countIn G A=0 ∧ clique G (diffV S A) ∧
    (∀ x, A x → degreeIn G S x = k) := by
  have h1 := countCap G (diffV S A)
  have h2 := lowCharge ha hd
  exact ⟨by omega,cliqueOfEdges (by omega),fun x hx => tightLow ha hd (by omega) hx⟩

theorem fullLowDeg (ha : inside A S) (hd : ∀ x, A x → degreeIn G S x ≤ k)
    (he : chooseTwo (card (diffV S A)) + k*card A ≤ countIn G S)
    (hh : k < card (diffV S A)) (hx : S x) : k ≤ degreeIn G S x := by
  obtain ⟨_,hc,hl⟩ := priceAtEquality ha hd he
  by_cases h : A x
  · rw [hl _ h]; exact Nat.le_refl _
  have h1 := coreCliqueMin (x:=x) (X:=diffV S A) ⟨hx,h⟩ hc
  have := degreeMono (diff_in S A) (G:=G) (H:=G) (fun _ h _ => h) x
  omega

theorem extraCharge {A U : VSet n} (ha : inside A S) (hu : inside U A)
    (hd : ∀ x, A x → degreeIn G S x ≤ k+1)
    (hl : ∀ x, A x → ¬U x → degreeIn G S x ≤ k) :
    countIn G S + countIn G A ≤ countIn G (diffV S A) + k*card A + card U := by
  by_cases hh : 0 < card U
  · obtain ⟨x,hx⟩ := cardPos hh
    have h1 := removeOneCard hx
    have h2 := removeOneCard (hu x hx)
    have ht := lowStep G ha (hu x hx)
    have h3 := hd x (hu x hx)
    have h4 := extraCharge (A:=without A x) (U:=without U x)
      (fun _ h => ha _ h.1) (fun _ h => ⟨hu _ h.1,h.2⟩)
      (fun _ h => hd _ h.1) (fun _ h hn => hl _ h.1 (fun h' => hn ⟨h',h.2⟩))
    rw [←h1,←h2,Nat.mul_succ]
    omega
  have hu' : ∀ x, ¬U x := fun _ h => hh (List.length_pos_of_mem (vertexMem.mpr h))
  exact Nat.le_trans (lowCharge ha (fun x h => hl x h (hu' x))) (Nat.le_add_right _ _)
termination_by card U
decreasing_by omega

theorem disjointDeg (h1 : inside A S) (h2 : inside B S) (hd : apart A B)
    (hx : S x) (ha : ∀ z, A z → adj G x z) (hb : ∀ z, B z → adj G x z) :
    card A + card B ≤ degreeIn G S x :=
  disjointCard hd (fun z h => indAdj.mpr ⟨ha z h,hx,h1 _ h⟩)
    (fun z h => indAdj.mpr ⟨hb z h,hx,h2 _ h⟩)

theorem fullDegree (hx : S x) (h : ∀ y, S y → x ≠ y → adj G x y) :
    degreeIn G S x + 1 = card S := by
  have hh : neighbors (induced G S) x = without S x := by
    funext y
    exact propext ⟨fun ha => ⟨(indAdj.mp ha).2.2,(adjNe ha).symm⟩,
      fun hy => indAdj.mpr ⟨h _ hy.1 hy.2.symm,hx,hy.1⟩⟩
  unfold degreeIn deg
  rw [hh,removeOneCard hx]

def universalSet (G : Graph n) (S : VSet n) : VSet n :=
  fun x => S x ∧ ∀ y, S y → x ≠ y → adj G x y

def ordinarySet (G : Graph n) (S : VSet n) := diffV S (universalSet G S)

def highOrdinary (G : Graph n) (S : VSet n) (i : Nat) : VSet n :=
  fun x => ordinarySet G S x ∧ i ≤ degreeIn G S x

theorem universal_in (G : Graph n) (S : VSet n) : inside (universalSet G S) S := fun _ h => h.1

theorem universalFull (G : Graph n) (S : VSet n) :
    fullCut G (universalSet G S) (ordinarySet G S) :=
  fun _ y hx hy => hx.2 y hy.1 (fun h => hy.2 (h ▸ hx))

theorem universalCount {a : Fin n} {U : VSet n} (hu : inside U S)
    (h : ∀ x, U x → ∀ y, S y → x ≠ y → adj G x y)
    (hc : ∀ x, S x → ¬U x → degreeIn G S x ≤ i) (hi : ¬U a) (ha : S a) :
    card U ≤ i :=
  Nat.le_trans (cardMono (T:=neighbors (induced G S) a)
    (fun x hx => indAdj.mpr ⟨adjSym (h x hx _ ha (fun he => hi (he ▸ hx))),ha,hu _ hx⟩))
      (hc a ha hi)


theorem diff_diff {U : VSet n} (hu : inside U S) : diffV S (diffV S U) = U := by
  funext x
  apply propext
  simp [diffV]
  specialize hu x
  grind

theorem degreeDiff (G : Graph n) (ha : inside A S) (hx : S x) (hn : ¬A x) :
    degreeIn G S x = degreeIn G (diffV S A) x + card (into G A x) := by

  have hh : inside (into G A x) (neighbors (induced G S) x) :=
    fun _ h => indAdj.mpr ⟨h.2,hx,ha _ h.1⟩
  have he : diffV (neighbors (induced G S) x) (into G A x) =
      neighbors (induced G (diffV S A)) x := by
    funext y
    apply propext
    change adj (induced G S) x y ∧ ¬(A y ∧ adj G x y) ↔ adj (induced G (diffV S A)) x y
    rw [indAdj,indAdj]
    unfold diffV
    grind
  have h1 := cardSubtract hh
  rw [he] at h1
  unfold degreeIn deg
  omega

theorem usualBound (hx : S x) : degreeIn G S x + 1 ≤ card S := by
  rw [←removeOneCard hx]
  exact Nat.add_le_add_right (cardMono fun _ h => ⟨(indAdj.mp h).2.2,(adjNe h).symm⟩) _

theorem degreeOrdinary (hc : ClosedPath H S) (hs : card S = 2*i+1)
    (hmin : ∀ x, S x → i-1 ≤ degreeIn H S x) (hx : ordinarySet H S x) :
    degreeIn H S x ≤ i := by
  apply Classical.byContradiction
  intro h
  apply hx.2
  refine ⟨hx.1, fun y hy hne => ?_⟩
  exact Classical.byContradiction fun hh => by
    have := hc.lowSum x y hx.1 hy hne hh
    have := hmin _ hy
    omega

theorem highLink (hc : ClosedPath H S) (hs : card S = 2*i+1)
    (hx : highOrdinary H S i x) (hy : highOrdinary H S i y) (hne : x ≠ y) :
    adj H x y := by
  exact Classical.byContradiction fun hh => by
    have := hc.lowSum x y hx.1.1 hy.1.1 hne hh
    have := hx.2
    have := hy.2
    omega

theorem hiSum (hc : ClosedPath H S) (hs : card S = 2*i+1)
    (hmin : ∀ x, S x → i-1 ≤ degreeIn H S x)
    (hu : card (universalSet H S) ≤ i) :
    card (universalSet H S) + card (highOrdinary H S i) ≤ i + 1 := by
  by_cases hh : 0 < card (highOrdinary H S i)
  · obtain ⟨x,hx⟩ := cardPos hh
    have h1 := degreeOrdinary hc hs hmin hx.1
    have h2 := removeOneCard hx
    have h3 := disjointDeg (universal_in H S)
      (B:=without (highOrdinary H S i) x) (fun _ h => h.1.1.1)
      (fun _ ha hb => hb.1.1.2 ha) hx.1.1
      (fun _ h => (universalFull H S).symm _ _ hx.1 h)
      (fun _ h => highLink hc hs hx h.1 h.2.symm)
    omega
  omega

theorem degreeSumOrdinary (hc : ClosedPath H S) (hs : card S = 2*i+1)
    (hi : 0 < i) (hmin : ∀ x, S x → i-1 ≤ degreeIn H S x) :
    2*countIn H S ≤ 2*i * card (universalSet H S) +
      (i-1) * card (ordinarySet H S) + card (highOrdinary H S i) := by
  have hu := universal_in H S
  have h1 := lowCharge (G:=H) (k:=2*i) hu (fun _ h => by
    have := fullDegree (G:=H) h.1 h.2
    omega)
  have h2 := extraCharge (G:=H) (k:=i-1) (A:=ordinarySet H S) (U:=highOrdinary H S i)
    (diff_in S _) (fun _ h => h.1) (fun x hx => by
      have := degreeOrdinary hc hs hmin hx
      omega) (fun x hx hh => Nat.le_pred_of_lt (Nat.lt_of_not_ge (fun h => hh ⟨hx,h⟩)))
  unfold ordinarySet at *
  rw [diff_diff hu] at h2
  omega


theorem cardOrdinary (G : Graph n) (S : VSet n) :
    card (universalSet G S) + card (ordinarySet G S) = card S :=
  cardSubtract (universal_in G S)

theorem ordinaryDegree (hx : ordinarySet H S x) :
    degreeIn H S x = degreeIn H (ordinarySet H S) x + card (universalSet H S) := by
  have he : into H (universalSet H S) x = universalSet H S :=
    eqOfCard (fun _ h => h.1)
      (cardMono fun _ h => ⟨h,(universalFull H S).symm _ _ hx h⟩)
  rw [degreeDiff H (universal_in H S) hx.1 hx.2,he]
  rfl

theorem internalHigh (hu : card (universalSet H S) = i-1) (hi : 0 < i)
    (hx : ordinarySet H S x) (hy : ordinarySet H S y) (ha : adj H x y) :
    highOrdinary H S i x := by
  have h1 : 0 < degreeIn H (ordinarySet H S) x :=
    List.length_pos_of_mem (vertexMem.mpr (indAdj.mpr ⟨ha,hx,hy⟩))
  exact ⟨hx, by rw [ordinaryDegree hx]; omega⟩

theorem ordinaryEdgeCap (hc : ClosedPath H S) (hs : card S = 2*i+1)
    (hi : 0 < i) (hmin : ∀ x, S x → i-1 ≤ degreeIn H S x)
    (hu : card (universalSet H S) = i-1) (hg : subgraph G H) :
    countIn G (ordinarySet H S) ≤ 1 := by
  have h1 := hiSum hc hs hmin (by omega)
  have h2 := chooseMonotone (show card (highOrdinary H S i) ≤ 2 by omega)
  have h3 : countIn G (ordinarySet H S) ≤ countIn H (highOrdinary H S i) := by
    apply monoSize
    intro e he
    have ha := edgeAdj (hg _ he.1)
    exact ⟨hg _ he.1,internalHigh hu hi he.2.1 he.2.2 ha,
      internalHigh hu hi he.2.2 he.2.1 (adjSym ha)⟩
  exact Nat.le_trans h3 (Nat.le_trans (countCap _ _) h2)

theorem lonelyFull
    (hd : card (diffV S A) ≤ degreeIn G S x) (hn : ∀ y, A y → ¬adj G x y) :
    ∀ y, diffV S A y → adj G x y := by
  intro y hy
  apply intoFull (G:=G) (x:=x) _ hy
  apply Nat.le_trans hd
  exact cardMono fun y hh => ⟨⟨(indAdj.mp hh).2.2,fun ha => hn y ha (indAdj.mp hh).1⟩,
    (indAdj.mp hh).1⟩

end
end MixedForest
