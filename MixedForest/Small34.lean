import MixedForest.PathWitness

/-! # A triple and a four-vertex path on every host -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

theorem swapLoss (hr : rep c G) (e : Edge n) (S : VSet n) :
    countIn G S ≤ countIn (swapIn c G e) S + 1 := by
  have hh := discardLoss hr.1 S [c e]
  rw [List.length_singleton] at hh
  refine Nat.le_trans hh (Nat.add_le_add_right (monoCount ?_ S) _)
  exact fun f hf => Or.inr ⟨hf.1,fun h => hf.2 (by simp [h])⟩

theorem cheapSix (hs : card S=6) (G : Graph n) :
    ∃ v, S v ∧ 3*degreeIn G S v ≤ countIn G S := by
  obtain ⟨v,hv,hd⟩ := getCheap (G:=G) (S:=S) (k:=countIn G S/3+1)
    (by rw [hs];omega)
  exact ⟨v,hv,by omega⟩

/-- In the dense terminal case the desired neighbor is chosen *after*
the spoke color has been banned. -/
theorem denseNeighbor (hs : card S=6) (hv : S v)
    (he : 11 ≤ countIn G S) (he' : 7 ≤ countIn G (without S v)) :
    ∃ u, S u ∧ adj G v u ∧ 4 ≤ countIn G (without (without S v) u) := by
  have h5 := removeOneCard hv
  have hc := countCap G (without S v)
  rw [show card (without S v)=5 by omega,show chooseTwo 5=10 by decide] at hc
  let A := neighbors (induced G S) v
  have ha : inside A (without S v) := fun u h =>
    ⟨(indAdj.mp h).2.2,(adjNe (indAdj.mp h).1).symm⟩
  have hd : countIn G S = countIn G (without S v)+card A := eraseCount G S v
  have hw := cardMono ha
  obtain ⟨u,hu⟩ := cardPos (S:=A) (by omega)
  apply Classical.byContradiction
  intro hn
  have hb : ∀ y, A y → countIn G (without S v) ≤ 3+degreeIn G (without S v) y := by
    intro y hy
    have ht := Nat.lt_of_not_ge (show ¬4 ≤ countIn G (without (without S v) y) from
      fun h => hn ⟨y,(ha y hy).1,(indAdj.mp hy).1,h⟩)
    have := eraseCount G (without S v) y
    omega
  have := usualBound (G:=G) (ha u hu)
  have := hb u hu
  have h1 := minCharge (G:=G) (k:=4) ha (fun y hy => by have := hb y hy;omega)
  have h2 := Nat.le_trans (countCap G A) (chooseMonotone (show card A ≤ 5 by omega))
  rw [show chooseTwo 5=10 by decide] at h2
  by_cases ha4 : card A=4
  · have h3 := countCap G A
    rw [ha4,show chooseTwo 4=6 by decide] at h3
    omega
  omega

theorem sixDenseEnd (hr : rep c G) (hs : card S=6)
    (hx : ¬S x) (he : 12 ≤ countIn G S) : HasRainbowCopy c [3,4] := by
  obtain ⟨v,hv,hd⟩ := cheapSix hs G
  obtain ⟨e,heq⟩ := pairExists (show x ≠ v by grind)
  have ha : adj (swapIn c G e) x v := ⟨e,by simp [heq],.inl rfl⟩
  have h1 := swapLoss hr e S
  have h2 := swapLoss hr e (without S v)
  have h3 := eraseCount G S v
  obtain ⟨u,hu,hb,hc⟩ := denseNeighbor (G:=swapIn c G e) hs hv (by omega) (by omega)
  have hv' := removeOneCard hv
  have hu' := removeOneCard (show without S v u from ⟨hu,(adjNe hb).symm⟩)
  obtain ⟨Q,hq,hl⟩ := traceableFour (by omega) hc
  have hp := path3 (show allV n x from trivial) (show allV n v from trivial)
    (show allV n u from trivial) ha hb (by grind)
  apply splitPack (exchange hr e) hp hq _ (by simp : 3 ∈ [3,4]) rfl (by simp [hl])
  intro y hy h
  obtain ⟨⟨hS,hn⟩,hn'⟩ := hq.2.2.1 _ h
  simp at hy
  grind


theorem sixOuterEnd (hr : rep c G) (hs : card S=6) (he : 10 ≤ countIn G S)
    (hx : ¬S x) (hy : ¬S y) (ha : adj G x y)
    (hsafe : ∀ z, S z → ∀ e ∈ edgeBetween y z,
      ∃ f, G f ∧ endsIn S f ∧ c f = c e) : HasRainbowCopy c [3,4] := by
  obtain ⟨v,hv,hd⟩ := cheapSix hs G
  obtain ⟨e,heq⟩ := pairExists (show y ≠ v by grind)
  have hm : e ∈ edgeBetween y v := by simp [heq]
  have hb : adj (swapIn c G e) y v := ⟨e,hm,.inl rfl⟩
  obtain ⟨f,hf,hfs,hfc⟩ := hsafe v hv _ hm
  have ha' : adj (swapIn c G e) x y := by
    obtain ⟨g,hg,he'⟩ := ha
    refine ⟨g,hg,.inr ⟨he',?_⟩⟩
    intro h
    obtain rfl := repInject hr.1 hf he' (hfc.trans h.symm)
    have := pairVertices hg
    unfold endsIn at hfs
    grind
  have h1 := swapLoss hr e (without S v)
  have h2 := eraseCount G S v
  have h3 := removeOneCard hv
  have hp := path3 (show allV n x from trivial) (show allV n y from trivial)
    (show allV n v from trivial) ha' hb (by grind)
  have hf : hasPath (swapIn c G e) (without S v) 4 := by
    apply Classical.byContradiction
    intro h
    have := egAvoid (by decide) h
    omega
  obtain ⟨Q,hq,hl⟩ := hf
  apply splitPack (exchange hr e) hp hq _ (by simp : 3 ∈ [3,4]) rfl (by simp [hl])
  intro z hz h
  obtain ⟨hz',hne⟩ := hq.2.2.1 _ h
  simp at hz
  grind

theorem tripleFourForces (hn : 7 ≤ n) (hk : max 12 (n+2) ≤ UsesColors c) :
    HasRainbowCopy c [3,4] := by
  have h6 : HasRainbowCopy c [6] := by
    apply Classical.byContradiction
    intro h
    have h1 := arWitness h
    have h2 := yuanEvenPath (m:=3) (by decide) (n:=n) (by omega)
    change antiRamsey n [6] = max 7 ((1*n+1-1)+1) at h2
    omega
  obtain ⟨R,hr,P,hp,hl⟩ := pathRepresentative (by decide) h6
  apply Classical.byContradiction
  intro hno
  obtain ⟨hk',hbound,hout⟩ := sixPart hr hp hl hno
  have hs := (cardList hp.2.1).trans hl
  by_cases he : 0 < countIn R (outside (verts P))
  · obtain ⟨x,y,hx,hy,ha⟩ := someEdge he
    apply hno
    exact sixOuterEnd hr hs (by omega) hx hy ha (fun z hz => hout _ _ hy hz)
  have ht := cardOutside (verts P)
  obtain ⟨x,hx⟩ := cardPos (S:=outside (verts P)) (by omega)
  exact hno (sixDenseEnd hr hs hx (by omega))

theorem tripleFourClassification (hn : 7 ≤ n) :
    antiRamsey n [3,4] = mixedValue n [3,4] := by
  have hm : IsMixed [3,4] := by simp [IsMixed]
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower n _ hm hn)
  intro c h
  apply Nat.le_of_not_gt
  intro ht
  rw [mixedValue_general (.inl (by decide : 2 ∉ [3,4]))] at ht
  change max 11 ((1*n-1)+1+1)<UsesColors c at ht
  exact h (tripleFourForces hn (by omega))


theorem mixedPairOrders (h : IsMixed F) :
    ∃ i j J, F.Perm (i::j::J) ∧ 3 ≤ i ∧ i%2=1 ∧ 2 ≤ j ∧ j%2=0 := by
  obtain ⟨i,hi,ho⟩ := h.2.1
  obtain ⟨j,hj,he⟩ := h.2.2
  have hp := List.perm_cons_erase hi
  have hm : j ∈ F.erase i := (List.mem_cons.mp (hp.mem_iff.mp hj)).resolve_left (by omega)
  exact ⟨i,j,_,hp.trans ((List.perm_cons_erase hm).cons i),
    by have := h.1 i hi;omega,ho,h.1 j hj,he⟩

theorem smallestNoPair (h : IsMixed F) (h2 : 2 ∉ F) :
    7 ≤ F.sum ∧ (F.sum ≤ 7 → F.Perm [3,4]) := by
  obtain ⟨i,j,J,hp,h1,h2',h3,h4⟩ := mixedPairOrders h
  have he : j ≠ 2 := by intro e;apply h2;apply hp.mem_iff.mpr;simp [e]
  have hs := perm_total hp
  simp only [List.sum_cons] at hs
  refine ⟨by omega,?_⟩
  intro hle
  have hx : J=[] := by
    cases J with
    | nil => rfl
    | cons a t =>
      rw [List.sum_cons] at hs
      have := h.1 a (hp.mem_iff.mpr (by simp))
      omega
  rwa [show i=3 by omega,show j=4 by omega,hx] at hp

/-- Every mixed spanning instance, including the extra color exactly
when a pair occurs without a triple. -/
theorem spanningClassification (h : IsMixed F) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  by_cases h2 : 2 ∈ F
  · rw [mixedValue_spanning h2,spanningWithPair h h2]
  obtain ⟨hle,hsmall⟩ := smallestNoPair h h2
  by_cases hl : F.sum ≤ 7
  · have hp := hsmall hl
    rw [perm_ar hp (Nat.le_refl _),perm_value hp]
    exact tripleFourClassification hle
  exact initialClassification h (Nat.le_refl _) (by simp only [initialPrice,h2,ite_false];split <;> omega)

end
end MixedForest
