import MixedForest.JointAccount

/-! # A polynomial certificate for the junction saving -/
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


theorem rimGapBudget (k : Nat) : Nat.max (8*k) ((k+1)*(k+1)) ≤ (k+1)*(k+1)+8 := by
  have : 8*k≤(k+1)*(k+1)+8 := by
    by_cases h : k≤2
    · have := Nat.zero_le (k*k)
      grind
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤k by omega)
    have := Nat.zero_le (u*u)
    grind
  exact Nat.max_le.mpr ⟨this,by omega⟩

theorem rimScale (q b η : Nat) :
    b*(b+2*q+3)≤rimWidth q b η := by
  unfold rimWidth
  grind

theorem rimCharge (hb : 2≤b) (ht : p+t=b)
    (hs : 2*b*(μ+2)+a*rimWidth q b η ≤ p*rimWidth q b η+2*b*a) :
    2*(μ+2)+t*(b+2*q+3)+a*(b+2*q+1)≤rimWidth q b η := by
  have hu := rimScale q b η
  have h₁ := Nat.mul_le_mul_left (a+t) hu
  have h₂ := congrArg (· * rimWidth q b η) ht
  apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
  grind

theorem rimPoly (hq : 1≤q) (he : η≤1) (ht : p+t=b)
    (hc : 8*chooseTwo p+8*p*(q+2+2*t) ≤
      8*μ+Nat.max (8*(q+2+2*t)) ((q+3+2*t)*(q+3+2*t)))
    (hs : 2*(μ+2)+t*(b+2*q+3)+a*(b+2*q+1)≤rimWidth q b η) :
    12*b*t + 4*a*(b+2*q+1) + 8*η ≤ 5*q*q+18*q+9+(4*q+12)*t+16*t*t := by
  have := twiceChoose p
  have := widthFormula (b:=b) hq he
  have hx := rimGapBudget (q+2+2*t)
  rw [show q+2+2*t+1=q+3+2*t by omega] at hx
  subst b
  grind

theorem RimCase.polynomial (h : RimCase c F q b η G C x f p w μ E) (ht : p+t=b) :
    12*b*t + 8*η ≤ 5*q*q+18*q+9+(4*q+12)*t+16*t*t ∧
    (3*t+1≤q → 4*b*q+3*q*q+8*η ≤ 4*b+28*q*t+22*q+16*t*t+24*t+13) := by
  obtain ⟨hq,hb,he,_⟩ := h.toNoPairCase.params
  have hc := h.chords.2 t ht
  have hs {a} (ha : 2*b*(μ+2)+a*rimWidth q b η ≤ p*rimWidth q b η+2*b*a) :=
    rimPoly hq (by omega : η≤1) ht hc (rimCharge (by omega) ht ha)
  refine ⟨by simpa using hs (a:=0) (by simpa using h.atCrossing),?_⟩
  intro h'
  have hm := hs (h.junctionAccount ht h')
  have hh := Nat.sub_add_cancel h'
  have := congrArg (· * (b+2*q+1)) hh
  grind

theorem RimCase.low (h : RimCase c F q b η G C x f p w μ E)
    (hD : rimWidth q b η≤b*(2*b+q)+1) : 2*b+q+3 < 4*p := by
  have hp := h.cap.2
  have := h.many
  apply Nat.lt_of_not_ge;intro hl
  have := Nat.mul_le_mul_left p hD
  have := Nat.mul_le_mul_left b (h.chords.1 hl)
  have := h.atCrossing
  grind


theorem wideRim (hq : 1≤q) (hb : 2*q≤b) (he : η=1 ∨ η=0 ∧ 2*q+2≤b)
    (ht : 3*q+3≤b ∨ 9≤q ∨ 7≤q ∧ 2*q+1≤b ∨ 4≤q ∧ 2*q+2≤b) :
    rimWidth q b η≤b*(2*b+q) := by
  have := widthFormula (b:=b) hq (by omega : η≤1)
  rcases ht with h|h|⟨hj,h⟩|⟨hj,h⟩
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (u*u)
    have := Nat.zero_le (v*v)
    grind
  · by_cases ht : b=2*q
    · subst b
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      have := Nat.zero_le (v*v)
      grind
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2*q+1≤b by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (u*u)
    have := Nat.zero_le (v*v)
    grind
  all_goals
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hj
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (u*u)
    have := Nat.zero_le (v*v)
    grind

theorem junctionInterval (hq : 4≤q) (hb : 3*q+6≤b ∨ 8≤q ∧ 3*q≤b ∨ 7≤q ∧ 3*q+1≤b) :
    73*q*q+154*q+61 + 36*b < 36*b*q := by
  rcases hb with h|⟨hq',h⟩|⟨hq',h⟩
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (v*v)
    grind
  all_goals
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq'
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (v*v)
    grind


theorem noWeighted (hq : 4≤q) (hb : 3*q≤b)
    (hc : 73*q*q+154*q+61+36*b<36*b*q)
    (ht : 4*t+q+3<2*b)
    (hu : 12*b*t+8*η ≤ 5*q*q+18*q+9+(4*q+12)*t+16*t*t)
    (hv : 3*t+1≤q → 4*b*q+3*q*q+8*η ≤ 4*b+28*q*t+22*q+16*t*t+24*t+13) :
    False := by
  by_cases he : 3*t+1≤q
  · have := hv he
    have := Nat.mul_le_mul_left q he
    have := Nat.mul_le_mul he he
    grind
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le (show q≤3*t+1 by omega)
  have := Nat.mul_le_mul_right v (show 3*(4*t+q+3)+4*q≤9*b+4 by omega)
  have := congrArg (·*b) hv'
  have := congrArg (·*q) hv'
  have := congrArg (·*t) hv'
  grind

theorem smallWeighted (hq : 1≤q) (hb : 3*q+3≤b)
    (h₀ : 5*q*q+22*q+37<12*b) (ht : 4*t+q+3<2*b)
    (hu : 12*b*t+8*η ≤ 5*q*q+18*q+9+(4*q+12)*t+16*t*t) : t=0 := by
  by_cases hz : t=0
  · exact hz
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
  have := Nat.mul_le_mul_right v (show 4*(1+v)+q+3+4≤3*b by omega)
  grind

theorem RimCase.wideElimination (h : RimCase c F q b η G C x f p w μ E)
    (hq : 2≤q)
    (hb : 3*q+6≤b ∨ 8≤q ∧ 3*q≤b ∨ 7≤q ∧ 3*q+1≤b) : False := by
  obtain ⟨_,hb',he,_⟩ := h.toNoPairCase.params
  have hh := wideRim (by omega : 1≤q) hb' he (by omega)
  have hf := h.low (by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.cap.2
  obtain ⟨hu,hv⟩ := h.polynomial ht.symm
  by_cases hq' : 4≤q
  · exact noWeighted hq' (by omega) (junctionInterval hq' hb) (by omega) hu hv
  have : q=2 ∨ q=3 := by omega
  have hh' : 5*q*q+22*q+37<12*b := by rcases this with rfl|rfl <;> omega
  have := smallWeighted (by omega) (by omega) hh' (by omega) hu
  subst t
  specialize hv (by omega)
  have : q=2 ∨ q=3 := by omega
  rcases this with rfl|rfl <;> grind

end
end MixedForest
