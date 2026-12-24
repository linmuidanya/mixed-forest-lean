import MixedForest.LeafBudget

/-! # Completing the spanning pattern of order eight -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem toOldPair (hr : Reserved c R u v (allV n))
    (hD : countIn R (free u v) + 4 ≤ UsesColors c) (y : Fin n) :
    ∃ z, without (free u v) y z ∧ (adj R u z ∨ adj R v z) := by
  have h1 := reservePriceExact hr
  by_cases hh : 2 ≤ degreeIn R (without (allV n) v) u
  · obtain ⟨z,hz,ha,h⟩ := hasOther hh y
    exact ⟨z,⟨⟨(adjNe ha).symm,hz.2⟩,h⟩,.inl ha⟩
  obtain ⟨z,hz,ha,h⟩ := hasOther (G:=R) (S:=without (allV n) u) (x:=v) (by omega) y
  exact ⟨z,⟨⟨hz.2,(adjNe ha).symm⟩,h⟩,.inr ha⟩

theorem starFinish (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum=8) (hm : card (free u v)=6)
    (hk : 12 ≤ UsesColors c)
    (he : countIn R (without (free u v) y)=2)
    (hy : universalSet R (free u v) y)
    (hh : ∀ z, without (free u v) y z → 1 ≤ countIn R (without (without (free u v) y) z)) :
    HasRainbowCopy c F := by
  have h1 := eraseCount R (free u v) y
  have h2' := usualBound (G:=R) hy.1
  obtain ⟨z,hz,ha⟩ := toOldPair hr (by omega) y
  let B := without (without (free u v) y) z
  obtain ⟨p,q,hp,hq,hpq⟩ := someEdge (hh z hz)
  let T := without (without B p) q
  have hT : 2 ≤ card T := by
    have := removeOneCard hy.1
    have := removeOneCard hz
    have := removeOneCard hp
    have := removeOneCard (x:=q) (X:=without B p) ⟨hq,(adjNe hpq).symm⟩
    unfold T B at *;omega
  obtain ⟨a,b,hat,hbt,hab⟩ := twoVerts hT
  have hsf : free p q u := ⟨hp.1.1.1.symm,hq.1.1.1.symm⟩
  have hsf' : free p q v := ⟨hp.1.1.2.symm,hq.1.1.2.symm⟩
  have hsfz : free p q z := ⟨hp.2.symm,hq.2.symm⟩
  have hsfy : free p q y := ⟨hp.1.2.symm,hq.1.2.symm⟩
  have hP := path3 (S:=free p q) ⟨hat.1.2,hat.2⟩ hsfy ⟨hbt.1.2,hbt.2⟩
    (adjSym (hy.2 a hat.1.1.1.1 hat.1.1.1.2.symm))
    (hy.2 b hbt.1.1.1.1 hbt.1.1.1.2.symm) hab
  have hQ : ∃ Q, pathOn R (free p q) Q ∧ Q.length=3 ∧
      ∀ i ∈ Q, i=u ∨ i=v ∨ i=z := by
    rcases ha with hu|hv
    · exact ⟨_,path3 hsf' hsf hsfz (adjSym hr.pair) hu hz.1.2.symm,rfl,by simp⟩
    exact ⟨_,path3 hsf hsf' hsfz hr.pair hv hz.1.1.symm,rfl,by simp⟩
  obtain ⟨Q,hQ,hl,hi⟩ := hQ
  apply threePack hr.full hpq hP hQ _ h2 h3 (by decide) rfl (by omega)
  intro i hi' hQ'
  have hf : without (free u v) z i := by
    change i ∈ [a,y,b] at hi'
    simp at hi'
    rcases hi' with rfl|rfl|rfl
    · exact ⟨hat.1.1.1.1,hat.1.1.2⟩
    · exact ⟨hy.1,hz.2.symm⟩
    exact ⟨hbt.1.1.1.1,hbt.1.1.2⟩
  exact (hi i hQ').elim hf.1.1 (fun h => h.elim hf.1.2 hf.2)

theorem rawDegree (huv : u ≠ v) (hx : free u v x) (G : Graph n) :
    degreeIn G (allV n) x = degreeIn G (free u v) x +
      (if adj G u x then 1 else 0) + (if adj G v x then 1 else 0) := by
  rw [eraseDegree G (S:=allV n) (x:=v) trivial trivial hx.2,
    eraseDegree G (S:=without (allV n) v) (x:=u) ⟨trivial,huv⟩ ⟨trivial,hx.2⟩ hx.1,
    free_eq]

theorem pairSideFinish (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum=8) (hm : card (free u v)=6)
    (hk : 12 ≤ UsesColors c)
    (hx : free u v x) (hy : free u v y) (hxy : adj R x y)
    (hdx : degreeIn R (free u v) x=1) (hdy : degreeIn R (free u v) y=1)
    (he : countIn R (without (without (free u v) x) y) = 6) :
    HasRainbowCopy c F := by
  let S := free u v
  let B := without (without S x) y
  have ht : card B=4 := by
    have := removeOneCard hx
    have := removeOneCard (x:=y) (X:=without S x) ⟨hy,(adjNe hxy).symm⟩
    unfold B S at *;omega
  have h1 : countIn R (free u v) = 7 := by
    have := eraseDegree R hx hy (adjNe hxy).symm
    rw [ite_eq_left hxy] at this
    rw [eraseCount R (free u v) x,eraseCount R (without (free u v) x) y]
    omega
  have hD := reserveEdgePrice hr hxy
  rw [rawDegree (adjNe hr.pair) hx,rawDegree (adjNe hr.pair) hy,hdx,hdy] at hD
  have hvx : adj R v x := by
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h] at hD
    split at hD <;> split at hD <;> split at hD <;> omega
  have hvy : adj R v y := by
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h,ite_eq_left hvx] at hD
    split at hD <;> split at hD <;> omega
  obtain ⟨z,hz⟩ := cardPos (S:=B) (by omega)
  let A := verts [v,x,y]
  have hA : card A=3 := by
    unfold A;rw [cardList (by simp [hx.2.symm,hy.2.symm,adjNe hxy])];rfl
  have hAe : 3 ≤ countIn R A := trianglePrice (by simp [A,verts])
    (by simp [A,verts]) (by simp [A,verts]) hvx hvy hxy
  have hB := removeOneCard hz
  have hbm : 3 ≤ countIn R (without B z) := by
    have hde := usualBound (G:=R) hz
    have hE := eraseCount R B z
    change countIn R B=6 at he
    omega
  have hAB : apart A B := by
    intro t ht hb
    simp [A,verts] at ht
    exact ht.elim hb.1.1.2 (fun h => h.elim hb.1.2 hb.2)
  apply trianglesPrice hr.full hz.1.1.1.symm h2 h3 hs (A:=A) (B:=without B z)
    _ (fun _ h => ⟨h.1.1.1.1,h.2⟩) (fun _ h h' => hAB _ h h'.1)
    hA (by omega) hAe hbm
  intro t ht
  have hn : t ≠ z := fun h => hAB _ ht (h.symm ▸ hz)
  simp [A,verts] at ht
  exact ⟨ht.elim (fun h => h.symm ▸ (adjNe hr.pair).symm)
    (fun h => h.elim (fun h => h.symm ▸ hx.1) (fun h => h.symm ▸ hy.1)),hn⟩


theorem spanEightLeaf (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum=8) (hm : card (free u v)=6)
    (hk : 12 ≤ UsesColors c)
    (hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z)
    (hx : free u v x) (h1 : degreeIn R (free u v) x=1) :
    HasRainbowCopy c F := by
  obtain ⟨y,hy⟩ := cardPos (S:=neighbors (induced R (free u v)) x)
    (show 0 < degreeIn R (free u v) x by omega)
  obtain ⟨hxy,_,hy'⟩ := indAdj.mp hy
  apply Classical.byContradiction
  intro hn
  have hp := hr.price trivial hx
  let S := free u v
  let B := without (without S x) y
  have havoid : ∀ z, B z → adj R y z → countIn R (without B z) ≤ 1 := by
    intro z hz he
    apply Nat.le_of_not_gt
    intro h
    have ht : card (without B z) = 3 := by
      have := removeOneCard hx
      have := removeOneCard (x:=y) (X:=without S x) ⟨hy',(adjNe hxy).symm⟩
      have := removeOneCard hz
      unfold B S at *;omega
    obtain ⟨P,hP,hL⟩ := findP3 ht h
    apply hn
    apply threePack hr.full hr.pair (path3 hx hy' hz.1.1 hxy he hz.1.2.symm)
      (pathWiden hP (fun _ h => h.1.1.1)) _ h2 h3 (by decide) rfl (by omega)
    intro a ha ha'
    have hh := hP.2.2.1 _ ha'
    simp [verts,hh.1.1.2,hh.1.2,hh.2] at ha
  rcases leavesFloor hx hy' hxy hm (by omega) h1 hd havoid with ⟨he,hl⟩|⟨he,hl,hq⟩
  · exact hn (pairSideFinish hr h2 h3 hs hm hk hx hy' hxy h1 hl he)
  exact hn (starFinish hr h2 h3 hs hm hk he hl hq)

theorem spanEight (h : IsMixed F) (h2 : 2 ∈ F) (ht : F.sum=8) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  obtain ⟨j,hj,ho,hj',hj''⟩ := chooseOddSplit (i:=3) h h2 ht
  have h3 : 3 ∈ F := by rwa [show j=3 by omega] at hj
  rw [mixedValue_spanning h2,ite_eq_left h3]
  apply arBound.mpr
  intro c hn
  change UsesColors c ≤ chooseTwo (F.sum-3) + 1 + 0
  rw [show F.sum-3=5 by omega]
  change UsesColors c ≤ 11
  apply Nat.le_of_not_gt
  intro hk
  obtain ⟨R,u,v,hr⟩ := getReserve c (by omega)
  have hm : card (free u v)=6 := by have := free_card (adjNe hr.pair);omega
  have h1 : ∀ x, free u v x → 1 ≤ degreeIn R (free u v) x := by
    intro x hx
    apply Nat.le_of_not_gt
    intro he
    exact hn (spanEightIsolated hr hm h2 h3 ht hk hx (by omega))
  apply hn
  apply spanEightMin h h2 h3 ht hr hm
  intro x hx
  apply Nat.le_of_not_gt
  intro he
  exact hn (spanEightLeaf hr h2 h3 ht hm hk h1 hx (by have := h1 x hx;omega))

/-- The exceptional spanning value for every mixed order, when one
of the components is a single edge. -/
theorem spanningWithPair (h : IsMixed F) (h2 : 2 ∈ F) :
    antiRamsey F.sum F = chooseTwo (F.sum-3)+1+(if 3 ∈ F then 0 else 1) := by
  rw [←mixedValue_spanning h2]
  by_cases ht : 9 ≤ F.sum
  · exact spanNine h h2 ht
  by_cases hh : F.sum=8
  · exact spanEight h h2 hh
  by_cases hs : F.sum=7
  · exact spanSeven h h2 hs
  have := h.sizes
  exact twoBudget h (by omega) (Nat.le_refl _)

theorem spanningPairClassification (h : IsMixed F) (h2 : 2 ∈ F) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  rw [mixedValue_spanning h2]
  exact spanningWithPair h h2

end
end MixedForest
