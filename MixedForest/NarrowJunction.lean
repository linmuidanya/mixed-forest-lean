import MixedForest.SmallShift

/-! # Small excess and the two end values of the junction test -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}


theorem sixGap (hk : 6≤k) : Nat.max (8*k) ((k+1)*(k+1))=(k+1)*(k+1) := by
  apply Nat.max_eq_right
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  have := Nat.zero_le (u*u)
  grind

theorem secondExcess (h₀ : 2≤q) (hq : q≤6)
    (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b) :
    5*q*q+26*q+89<24*b := by
  rcases hh with hh|hh
  · have : q=5 ∨ q=6 := by omega
    rcases this with rfl|rfl <;> omega
  have := Nat.mul_le_mul_left q hq
  have h₁ : q=2 ∨ 3≤q := by omega
  rw [Nat.mul_assoc 5 q q]
  rcases h₁ with rfl|h₁ <;> omega

theorem smallExcessOnly (h₀ : 2≤q) (hq : q≤6) (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b)
    (ht : 2≤t) (hu : 4*t+q+2<2*b)
    (hc : 12*b*t≤5*q*q+18*q+1+(4*q+12)*t+16*t*t) : False := by
  have hh' := secondExcess h₀ hq hb hh
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  have := Nat.mul_le_mul_right v (show 4*(2+v)+q+3+8≤3*b by omega)
  grind

theorem RimCase.narrow (h : RimCase c F q b η G C x f p w μ E)
    (h₀ : 2≤q) (hq : q≤6) (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b)
    (ht : p+t=b) : t≤1 := by
  obtain ⟨_,_,he,_⟩ := h.toNoPairCase.params
  have hl := (h.nearLow h₀ (by omega)).1
  apply Nat.le_of_not_gt;intro hu
  apply smallExcessOnly h₀ hq hb hh hu (by omega)
  have hm := h.chords.2 _ ht
  rw [show q+3+2*t=q+2+2*t+1 by omega, sixGap (by omega)] at hm
  have hs := rimCharge (by omega) ht (a:=0) (q:=q) (η:=η) (μ:=μ)
    (by simpa using h.atCrossing)
  have := twiceChoose p
  have := widthFormula (b:=b) (by omega : 1≤q) (by omega : η≤1)
  subst b
  grind

theorem RimCase.noneZero (h : RimCase c F q b η G C x f b w μ E)
    (h₀ : 2≤q) (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b) : False := by
  have he : η=1 := by
    have := h.cap.1
    have := count_even_pos.mpr h.mixed.2.2
    have hf := h.flag
    unfold soleExtra at hf
    rw [ite_eq_left (by omega)] at hf;omega
  subst η
  have hu := (h.polynomial (t:=0) (by omega)).2 (by omega)
  by_cases hq : 3≤q
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (v*v)
    grind
  have : q=2 := by omega
  subst q
  have hb' : b=8 ∨ b=9 := by omega
  have h₁ := h.junctionAccount (t:=0) (by omega) (by omega)
  have h₂ := h.chords.2 0 (by omega)
  rcases hb' with rfl|rfl <;>
    simp [rimWidth,chooseTwo] at h₁ h₂ <;> omega


theorem RimCase.noneFirst (h : RimCase c F q b η G C x f p w μ E)
    (h₀ : 2≤q) (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b) (ht : p+1=b) :
    False := by
  obtain ⟨_,_,he,_⟩ := h.toNoPairCase.params
  by_cases hq : 5≤q
  · have hu := (h.polynomial ht).2 (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (v*v)
    grind
  have hm := h.chords.2 _ ht
  rw [show q+3+2*1=q+2+2*1+1 by omega, sixGap (by omega)] at hm
  have hs := rimCharge (by omega) ht (a:=0) (q:=q) (η:=η) (μ:=μ)
    (by simpa using h.atCrossing)
  have := twiceChoose p
  have := widthFormula (b:=b) (by omega : 1≤q) (by omega : η≤1)
  have hn : 12*b≤5*q*q+22*q+29 := by subst b;grind
  have hq' : q=4 := by
    rcases show q=2 ∨ q=3 ∨ q=4 by omega with rfl|rfl|rfl <;> omega
  subst q
  have hp : p=15 := by omega
  subst p b
  have hh' := h.atCrossing
  have hr : rimWidth 4 (15+1) η≤462 := by unfold rimWidth;omega
  rw [show chooseTwo 15=105 by decide] at hm
  omega

theorem RimCase.narrowExclusion (h : RimCase c F q b η G C x f p w μ E)
    (h₀ : 2≤q) (hq : q≤6) (hb : 3*q≤b) (hh : 5≤q ∨ 4*q≤b) : False := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.cap.2
  have := h.narrow h₀ hq hb hh ht.symm
  rcases show t=0 ∨ t=1 by omega with rfl|rfl
  · rw [Nat.add_zero] at ht
    subst p;exact h.noneZero h₀ hb hh
  · exact h.noneFirst h₀ hb hh ht.symm

theorem RimCase.beyondFirstTwo (h : RimCase c F q b η G C x f p w μ E)
    (hq : 2≤q) (hb : 2*q+2≤b) : False := by
  have hl := h.toNoPairCase.params.2.2.2.1
  by_cases hj : 7≤q
  · exact h.sevenUp hj
  by_cases hf : 5∈F
  · exact h.excludeNearQuad hq hb (fiveQuad hf (by omega))
  have hm := (h.toNoPairCase.sparseFives hf).1
  by_cases hw : 5≤q ∨ 4*q≤b
  · exact h.narrowExclusion hq (by omega) hm hw
  have hodd : ∀ i∈F, i%2=1 → 2*3+1≤i := by
    intro i hi ha;have := h.sizes i hi;have : i≠5 := by grind
    omega
  have he := count_even_pos.mpr h.mixed.2.2
  have ho := h.odds;have hs := h.budget
  have h₇ : 7∈F := by
    apply Classical.byContradiction;intro h'
    have := oddEvenBudget h.sizes (a:=4) (d:=2) (by
      intro i hi ha;have := hodd i hi ha;have : i≠7 := by grind
      omega) (fun _ hi _ => h.sizes _ hi)
    omega
  have hh : ∃ d∈F, d%2=0 ∧ 4≤d ∧ d≤10 := by
    apply Classical.byContradiction;intro h'
    have := oddEvenBudget h.sizes hodd (d:=6) (by
      intro i hi ha
      have hu : ¬i≤10 := fun hv => h' ⟨i,hi,ha,h.sizes _ hi,hv⟩
      omega)
    omega
  obtain ⟨_,_,_,h'⟩ := withSevenQuad h₇ hh (by omega)
  exact h.excludeNearQuad hq hb h'

end
end MixedForest
