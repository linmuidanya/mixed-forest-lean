import MixedForest.TriplePacking

/-! # Deleting a leaf and its support from a six-vertex residual -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem countInside (G : Graph n) (ha : inside A S) :
    countIn G A ≤ countIn G S :=
  monoSize fun _ h => ⟨h.1,ha _ h.2.1,ha _ h.2.2⟩

theorem leafDegree (hx : S x) (hy : S y) (hxy : adj G x y) (hd : degreeIn G S x=1)
    (hz : S z) (hne : z ≠ x) (hne' : z ≠ y) :
    degreeIn G S z = degreeIn G (without S x) z := by
  have hxz : ¬adj G x z := fun h => by
    have := twoDegree hx hy hz hxy h hne'.symm
    omega
  rw [eraseDegree G hx hz hne,ite_eq_right hxz,Nat.add_zero]

theorem leavesFloor (hx : S x) (hy : S y) (hxy : adj G x y)
    (hm : card S=6) (he : 7 ≤ countIn G S) (h1 : degreeIn G S x=1)
    (hd : ∀ z, S z → 1 ≤ degreeIn G S z)
    (havoid : ∀ z, without (without S x) y z → adj G y z →
      countIn G (without (without (without S x) y) z) ≤ 1) :
    (countIn G (without (without S x) y)=6 ∧ degreeIn G S y=1) ∨
    (countIn G (without S y)=2 ∧ universalSet G S y ∧
      (∀ z, without S y z → 1 ≤ countIn G (without (without S y) z))) := by
  let B := without (without S x) y
  let U := into G B y
  have hb : card B=4 := by
    have := removeOneCard hx
    have := removeOneCard (x:=y) (X:=without S x) ⟨hy,(adjNe hxy).symm⟩
    unfold B;omega
  have hue : card U = degreeIn G (without S x) y := by
    have hh : U = neighbors (induced G (without S x)) y := by
      funext z
      apply propext
      change ((S z ∧ z ≠ x) ∧ z ≠ y) ∧ adj G y z ↔ adj (induced G (without S x)) y z
      rw [indAdj]
      unfold without
      have hne := adjNe hxy
      exact ⟨fun h => ⟨h.2,⟨hy,hne.symm⟩,h.1.1⟩,fun h => ⟨⟨h.2.2,(adjNe h.1).symm⟩,h.1⟩⟩
    rw [hh];rfl
  have hux : card U + 1 = degreeIn G S y := by
    rw [eraseDegree G hx hy (adjNe hxy).symm,ite_eq_left hxy,hue]
  have h2 : countIn G B + card U + 1 = countIn G S := by
    rw [eraseCount G S x,h1,eraseCount G (without S x) y,hue]
  have h3 : card U ≤ 4 := Nat.le_trans (intoCap G B y) (by omega)
  have h4 := countCap G B
  rw [hb] at h4;change _ ≤ 6 at h4
  by_cases h0 : card U=0
  · exact .inl ⟨show countIn G B=6 by omega,by omega⟩
  have h5 : ∀ z, U z → countIn G B ≤ 1 + degreeIn G B z := by
    intro z hz
    rw [eraseCount G B z]
    exact Nat.add_le_add_right (havoid z hz.1 hz.2) _
  have h6 : ∀ z, B z → 1 ≤ degreeIn G B z := by
    intro z hz
    by_cases hu : adj G y z
    · have := h5 z ⟨hz,hu⟩
      omega
    have h := hd z hz.1.1
    rw [leafDegree hx hy hxy h1 hz.1.1 hz.1.2 hz.2,
      eraseDegree G (x:=y) (S:=without S x) ⟨hy,(adjNe hxy).symm⟩ hz.1 hz.2,
      ite_eq_right hu,Nat.add_zero] at h
    exact h
  have h7 : countIn G B ≤ 4 := by
    obtain ⟨z,hz⟩ := cardPos (S:=U) (by omega)
    have := h5 z hz
    have := usualBound (G:=G) hz.1
    omega
  have h8 : countIn G B ≤ 3 := by
    apply Nat.le_of_not_gt
    intro hh
    obtain ⟨a,b,ha,hb',hab⟩ := twoVerts (A:=U) (by omega)
    have hA := h5 a ha
    have hB := h5 b hb'
    have hh' : countIn G (without B a) ≤ 1 := havoid _ ha.1 ha.2
    have h10 := eraseDegree G ha.1 hb'.1 hab.symm
    have h11 := eraseCount G (without B a) b
    split at h10 <;> omega
  have h9 : countIn G B = 2 := by
    apply Classical.byContradiction
    intro h
    have hh := minExtra (A:=B) (S:=B) (G:=G) (U:=U) (k:=1)
      (fun _ h => h) (fun _ h => h.1) h6 (fun z _ hz => by have := h5 z hz;omega)
    omega
  have h10 := fullOfDegree (G:=G) hy (by omega)
  have h11 : countIn G (without S y) = 2 := by
    have := eraseCount G S y
    omega
  refine .inr ⟨h11,h10,?_⟩
  intro z hz
  by_cases h : z=x
  · subst z
    rw [show without (without S y) x = B by
      funext i;apply propext;unfold B without;grind]
    omega
  have hzb : B z := ⟨⟨hz.1,h⟩,hz.2⟩
  have ht := removeOneCard hzb
  have hh' := minCharge (S:=B) (G:=G) (k:=1) (A:=without B z)
    (fun _ h => h.1) (fun _ h => h6 _ h.1)
  have hw : 1 ≤ countIn G (without B z) := by omega
  apply Nat.le_trans hw
  exact countInside G (fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)

end
end MixedForest
