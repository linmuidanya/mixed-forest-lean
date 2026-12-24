import MixedForest.Dock

/-! # Hall on the actual rows using the scaled price -/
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

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}


variable {V O K Y₀ : VSet n} {σ τ : Nat}

namespace HighRows
variable (h : HighRows q b η m ξ E p D)
include h

theorem earlyTest {j₀ : Nat} (hj : p-4<j₀) (hk : j₀≤2*q) :
    D<((j₀+1)/2)*(m+1-j₀) := by
  have hp := h.reserve
  have hq := h.many
  have hb := h.budget
  have hm := h.actual
  have he := h.degree
  have hd := h.price
  have hx := Nat.mul_le_mul_left (4*q+2) (show p≤j₀+3 by omega)
  have hy := h.toBridgeScale.proportional (show 1≤j₀ by omega) (by omega)
  apply Classical.byContradiction
  intro hh
  have hh' := Nat.le_of_not_lt hh
  have hD := Nat.mul_le_mul_right (m+1-j₀) (show j₀≤2*((j₀+1)/2) by omega)
  have hm' := congrArg (j₀*·) (show m+1-j₀+j₀=m+1 by omega)
  have hw : j₀*j₀+8*q≤(2*q+4)*j₀ := by
    have := Nat.mul_le_mul_right (j₀-4) hk
    have := congrArg (j₀*·) (show j₀-4+4=j₀ by omega)
    have := congrArg (2*q*·) (show j₀-4+4=j₀ by omega)
    grind
  have := Nat.mul_le_mul_right j₀ hq
  grind


theorem fullLinks {j₀ : Nat} (hb : 2*q≤b-q) (hj : 2*q≤j₀) (hk : j₀≤b+q) :
    D<((j₀+1)/2)*(m+1-j₀) := by
  have ht := h.anchor (Nat.min_eq_left hb).symm
  have he := h.extra
  have hm := h.actual
  have h₁ : b*(j₀+2*q)≤b*m+ξ+b :=
    Nat.le_trans (Nat.mul_le_mul_left b (show j₀+2*q≤b+3*q by omega)) he
  have h₂ : b*(q*(m-2*q+1))+q*ξ≤ b*(((j₀+1)/2)*(m+1-j₀))+b*ξ := by
    have h₃ := Nat.mul_le_mul_left (j₀-2*q) h₁
    have h₄ := congrArg (·*(b*m)) (Nat.sub_add_cancel hj)
    have h₅ := congrArg (·*b) (Nat.sub_add_cancel hj)
    have h₆ := congrArg (·*ξ) (Nat.sub_add_cancel hj)
    have h₇ := congrArg (·*(b*(j₀+2*q))) (Nat.sub_add_cancel hj)
    have h₈ := congrArg ((b*q)*·) (show m-2*q+1+2*q=m+1 by omega)
    have h₉ := congrArg ((b*j₀)*·) (show m+1-j₀+j₀=m+1 by omega)
    have hf := Nat.mul_le_mul_left (b*(m+1-j₀)) (show j₀≤2*((j₀+1)/2) by omega)
    have := Nat.mul_le_mul_right ξ (show j₀≤2*b by omega)
    grind
  exact Nat.lt_of_mul_lt_mul_left (a:=b) (by omega)

theorem finalTest {j₀ : Nat} (hb : b-q<2*q) (hj : 2*q≤j₀) (hk : j₀≤b+q)
    (hp : p-4<j₀) : D<slotPrice j₀ (b-q)*(m-j₀+1) := by
  have hq := h.many;have := h.budget
  have hh := h.price
  rcases h.tail j₀ hb hj hk with h'|h'
  · have hr : slotPrice j₀ (b-q) ≤ b := by unfold slotPrice;omega
    have := Nat.mul_le_mul_right ξ hr
    have := Nat.mul_le_mul_left b hh
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    grind
  have := Nat.mul_le_mul_left (4*q+2) (show p≤j₀+3 by omega)
  have := h.degree
  omega

theorem rows (hl : ℓ=min (2*q) (b-q)) :
    RowTest D m (b+q) (2*q) (p-4) ℓ := by
  intro j₀ hj hk he
  have hh := h.budget
  have hm := h.actual
  unfold requiredMisses
  by_cases hx : j₀<2*q
  · have hf := h.earlyTest (show p-4<j₀ by omega) (by omega)
    exact Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  by_cases hy : 2*q≤b-q
  · have hf := h.fullLinks hy (by omega) hk
    exact Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  have hf := h.finalTest (Nat.lt_of_not_le hy) (by omega) hk (by omega)
  rw [show j₀+2*q-(b+q)=j₀-(b-q) by omega,show m+1-j₀=m-j₀+1 by omega]
  exact hf

end HighRows

theorem NoPairCase.expensive (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hq : 7≤q) (hr : rep c G) (ha : card A=b)
    (hf : ∀ i,A i → p≤card (into G (outside A) i))
    (h₁ : 8*q+5<countIn G (outside A)) (h₂ : 5*card (outside A)<4*countIn G (outside A))
    (hg : OuterGates q b η (n-b-4) (advance n q b η) (countIn G (outside A)) p) :
    False := by
  let ℓ := min (2*q) (b-q)
  let m := n-b-4
  let t := p-4
  let r := min t ((m-ℓ+1)/2)
  have hS := h.scale hq
  have hc : card (outside A)=m+4 := by
    have := cardOutside A;have := h.params;unfold m;omega
  have hb := hS.budget;have hη := hS.flag
  have hp := h.cuts hr ha
  have hh : HighRows q b η m (advance n q b η) (countIn G (outside A)) p
      (holes G A (outside A)) := ⟨hS,hg,h₁,by omega⟩
  have hl := hh.links (ℓ:=ℓ) rfl
  have hm := hS.upper
  have hm' : b+q≤m := hS.actual
  have hM : card (outside A)-4=m := by omega
  have ht := strongStarts G A (η:=η) (ℓ:=ℓ) (by omega) hq (by omega) (by unfold m at hc;omega)
    h₂ (by omega) (by rwa [hM])
  have hp' := hh.reserve
  apply h.highStarts he hr ha ht (t:=t) (r:=r) (by omega) rfl (by unfold r;omega)
    (by unfold r ℓ;omega) (fun i hi => by have := hf _ hi;unfold t;omega)
  · rwa [hM]
  · rw [hM];exact hh.inner rfl rfl
  rw [hM];exact hh.rows rfl

end
end MixedForest
