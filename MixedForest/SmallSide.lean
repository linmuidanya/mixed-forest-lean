import MixedForest.LateCycle

/-! # Reserving a shortest subfamily for a separating side -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem sumAtLeast (h : ∀ i∈F, d≤i) : d*F.length ≤ F.sum := by
  induction F with
  | nil => simp
  | cons x F ih =>
    have := h x (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    simp [Nat.mul_add];omega

theorem sumAtMost (h : ∀ i∈F, i≤d) : F.sum ≤ d*F.length := by
  induction F with
  | nil => simp
  | cons x F ih =>
    have := h x (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    simp [Nat.mul_add];omega

theorem shortestSum (h : ∀ i∈F, ∀ j∈J, i≤j) :
    F.sum * J.length ≤ J.sum * F.length := by
  induction J with
  | nil => simp
  | cons x J ih =>
    have h₁ := sumAtMost (F:=F) (d:=x) (fun i hi => h i hi x (by simp))
    have h₂ := ih (fun i hi j hj => h i hi j (by simp [hj]))
    simp [Nat.mul_add,Nat.add_mul];omega

/-- For at least two nonsingleton odd blocks, the short side needs at most
`d` vertices. The complement fits a path of order `2*d+1`. -/
theorem smallSide (h : IsMixed F) (hn : 2∉F) (ht : 3∉F)
    (hq : q=oddCount F) (hd : d+1=matchingBudget F) (ha : 2≤q) :
    2*q+1≤d ∧ ∃ I J, F.Perm (I++J) ∧ q+1≤I.sum ∧ I.sum≤d ∧
      0<J.sum ∧ J.sum≤2*d+1 := by
  obtain ⟨E,O,hp,he,ho,-,hl,-⟩ := splitParity F
  have hE : 4≤E.sum := by
    obtain ⟨i,hi,hi'⟩ := h.2.2
    have hm := hp.mem_iff.mp hi
    have hiE : i∈E := (List.mem_append.mp hm).resolve_right (fun hh => by have := ho i hh;omega)
    have h₁ := sumAtLeast (F:=E) (d:=4) (by
      intro j hj
      have hJ := hp.mem_iff.mpr (List.mem_append_left _ hj)
      have := h.1 _ hJ;have := he _ hj
      have : j≠2 := fun hh => hn (hh ▸ hJ)
      omega)
    have h₂ := List.length_pos_of_mem hiE
    omega
  have hO (i) (hi : i∈O) : 5≤i := by
    have hI := hp.mem_iff.mpr (List.mem_append_right _ hi)
    have := h.1 _ hI;have := ho _ hi
    have : i≠3 := fun hh => ht (hh ▸ hI)
    omega
  have hs := perm_total hp
  rw [List.sum_append] at hs
  have := sum_eq_twice_budget_add_oddCount F
  have := sumAtLeast hO
  have hb : 2*q+1≤d := by omega
  let t := (q+5)/5
  let Z := O.mergeSort (fun i j => decide (i≤j))
  have hz : Z.Perm O := List.mergeSort_perm _ _
  have hz' : List.Pairwise (·≤·) Z := List.Pairwise.imp (fun e => of_decide_eq_true e)
    (List.pairwise_mergeSort (le:=fun i j : Nat => decide (i≤j))
      (by simp;omega) (by simp;omega) O)
  let I := Z.take t
  let D := Z.drop t
  have heq : I++D=Z := List.take_append_drop _ _
  have hI : I.length=t := by
    have := hz.length_eq
    rw [show I=Z.take t from rfl,List.length_take];unfold t;omega
  have hl' := hz.length_eq
  have hT : (I++D).Perm O := heq.symm ▸ hz
  have hm := hT.length_eq
  rw [List.length_append] at hm
  have h₁ := perm_total hT
  rw [List.sum_append] at h₁
  have h₂ := shortestSum (F:=I) (J:=D) (List.pairwise_append.mp (heq.symm ▸ hz')).2.2
  have h₃ := sumAtLeast (F:=I) (d:=5)
    (fun i hi => hO i (hT.mem_iff.mp (List.mem_append_left _ hi)))
  have h₄ : I.sum≤d := by
    have hx : I.sum*q ≤ O.sum*t := by
      rw [show q=I.length+D.length by omega,Nat.mul_add,←h₁,Nat.add_mul,←hI];omega
    by_cases hq' : q=2
    · rw [hq',show t=1 by unfold t;omega] at hx;omega
    have hy : 5*t≤2*q := by
      unfold t
      by_cases h5 : q≤4
      · have : (q+5)/5=1 := by omega
        omega
      omega
    apply Nat.le_of_mul_le_mul_right (c:=5*q) _ (by omega)
    have hh := Nat.mul_le_mul_left O.sum hy
    have h₀ := Nat.mul_le_mul_right q (show 2*O.sum≤5*d by omega)
    grind
  refine ⟨hb,I,D++E,hp.trans (List.perm_append_comm.trans ?_),by unfold t at *;omega,h₄,?_,?_⟩
  · rw [←List.append_assoc]
    exact hT.symm.append_right _
  · rw [List.sum_append];omega
  rw [List.sum_append];unfold t at *;omega

end
end MixedForest
