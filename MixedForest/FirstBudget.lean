import MixedForest.ManyShort

/-! # Restoring the first triple above an all-even forest -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem evenParent (hs : ∀ i ∈ J, 2 ≤ i) (ho : oddCount J=0) (h2 : 2 ∉ J)
    (hm : 3≤matchingBudget J) (hn : J.sum≤n) :
    antiRamsey n J + 1 = directPrice J.sum (matchingBudget J-2) (bonus J) n := by
  have hh := sum_eq_twice_budget_add_oddCount J
  have hJ : J.sum = 2*matchingBudget J := by omega
  rw [directPrice,hJ]
  have he := evenLinear (m:=matchingBudget J) (n:=n) (by omega) (by omega)
  have hc := count_components J
  by_cases h : 2≤J.length
  · have hF : IsEvenLinearForest J := by
      refine ⟨h,fun i hi => ⟨hs i hi,?_⟩⟩
      have : i%2 ≠ 1 := fun h' => Nat.ne_of_gt (count_odd_pos.mpr ⟨i,hi,h'⟩) ho
      omega
    rw [antiRamsey_even_linear_forest n _ J hF hJ (by omega),ite_eq_right h2,he,bonus,
      ite_eq_right (show evenCount J≠1 by omega),C]
    omega
  have h1 : J.length=1 := by
    have hne : J ≠ [] := fun h => by subst J;simp at hJ;omega
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp h1
  have hu : J=[2*matchingBudget J] := by rw [←hJ,hi];simp
  conv => lhs;lhs;rw [hu]
  rw [yuanEvenPath hm (by omega),he,bonus,ite_eq_left (show evenCount J=1 by omega),C]
  omega

/-- One triple and an even parent have the same even flag. -/
structure FirstData (N d b η : Nat) : Prop where
  budget : 2≤b
  order : N=2*b+5
  half : d=b+2
  flag : η≤1
  small : b=2 → η=1

theorem FirstData.cost (h : FirstData N d b η) (hn : N≤n)
    (hc : K₀ = chooseTwo (N-2)+2+ξ) (hl : K₀ = splitValue n b+2+η+L₀) :
    n+5 ≤ 2*N+ξ ∧ N+2*d ≤ n+2*b+L₀+1 ∧
    (n+2*b+L₀ < N+2*d →
      (b=2 ∧ (n=11 ∨ n=12) ∧ η=1) ∨ (b=3 ∧ n=14) ∨ (b=4 ∧ n=16 ∧ η=1)) := by
  obtain ⟨hb,ho,hd,he,h2⟩ := h
  subst d N
  have h₁ := splitExact (b:=b) (n:=n) (by omega)
  have h₂ := twiceChoose (2*b+5-2)
  have h₃ := twiceChoose (b+1)
  have hl' : 2*b*n + 2*η + 2*L₀ = b*(5*b+11)+6+2*ξ := by
    rw [show 2*b+5-2=2*b+3 by omega] at *
    grind
  have h₄ := Nat.le_mul_of_pos_left ξ (show 0 < b by omega)
  have h₅ := Nat.le_mul_of_pos_left L₀ (show 0 < b by omega)
  clear h₁ h₂ h₃ hc hl h₄ h₅
  by_cases hs : b≤4
  · have : b=2 ∨ b=3 ∨ b=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  have h₄ := Nat.le_mul_of_pos_left ξ (show 0 < b by omega)
  have h₅ := Nat.le_mul_of_pos_left L₀ (show 0 < b by omega)
  have hs' := Nat.mul_le_mul_left b (show 5 ≤ b by omega)
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega);grind
  · apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega);grind
  intro h
  have ht := Nat.mul_le_mul_left b (show n+2*b+L₀+1 ≤ 2*b+5+2*(b+2) by omega)
  grind

theorem firstTrial (h : FirstData N d b η) (hn : N ≤ n)
    (hk : directPrice N b η n ≤ UsesColors c)
    (hj : N = J.sum+3) (ha : ¬HasRainbowCopy c (3::J))
    (h₁ : antiRamsey (n-1) J+1 ≤ directPrice (N-3) (b-1) η (n-1))
    (h₃ : antiRamsey (n-3) J+1 ≤ directPrice (N-3) (b-1) η (n-3)) :
    ∃ D, Trial c J N D ∧ chooseTwo (N-2)+2 ≤ UsesColors c ∧
    chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N ∧ 3*d+1 ≤ D ∧ N+2*d ≤ D+4 ∧
    (D+3 < N+2*d →
      (b=2 ∧ (n=11 ∨ n=12) ∧ η=1) ∨ (b=3 ∧ n=14) ∨ (b=4 ∧ n=16 ∧ η=1)) ∧
    (4≤b → N+2*d ≤ D+3 → RestoreWindow N d 3 n D) := by
  have hb := h.budget
  have hd := h.half
  have ho := h.order
  unfold directPrice at *
  obtain ⟨ξ,hξ⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_max_left _ _) hk)
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_max_right _ _) hk)
  obtain ⟨hl1,hl2,hl3⟩ := h.cost hn hξ hL
  obtain ⟨hs1,hs2⟩ := splitFirstDel (b:=b) (n:=n) (by omega) (by omega)
  revert h₁ h₃
  clear hk
  have hc : chooseTwo (N-2)=chooseTwo (N-3-2)+(3*N-12) := by
    clear hξ hL hl1 hl2 hl3 hs1 hs2
    have hx := nextChoose (N-3)
    have hy := nextChoose (N-4)
    have hz := nextChoose (N-5)
    rw [show N-3+1=N-2 by omega] at hx
    rw [show N-4+1=N-3 by omega] at hy
    rw [show N-5+1=N-4 by omega] at hz
    rw [show N-3-2=N-5 by omega];omega
  intro h₁ h₃
  let D := min (3*N-12+ξ) (n+2*b-3+L)
  have ht : Trial c J N D := by
    clear hl2 hl3
    refine ⟨hj,hn,ha,?_,?_⟩
    · clear h₃;omega
    · clear h₁;unfold D;omega
  clear h₁ h₃ hs1 hs2 hc
  have h₀ : n ≤ UsesColors c := by
    clear hL hl3
    have hY := twiceChoose (N-2)
    have hZ := Nat.mul_le_mul_right (N-2) (show 6 ≤ N-2 by omega)
    omega
  clear hL
  have hm : 3*d+1 ≤ D := by unfold D;omega
  have hu : N+2*d ≤ D+4 := by unfold D;omega
  refine ⟨D,ht,by omega,by omega,hm,hu,fun h => hl3 (by unfold D at *;omega),?_⟩
  intro h4 hD
  have h' : RestoreData N d 3 (b-1) 1 := by constructor <;> omega
  refine restoreWindow (L₀:=L+2) h' hn hl1 (by omega) ?_ ?_ (ht.notLarge h₀ (by omega))
  · unfold D at hD;omega
  unfold D;omega

end
end MixedForest
