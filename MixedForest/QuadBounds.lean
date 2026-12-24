import MixedForest.FourShifts

/-! # Excluding a four-spacing obstruction at the true crossover -/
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


theorem RimCase.largeFloor (h : RimCase c F q b η G C x f p w μ E)
    (hk : K₀=2*b+q+2) (hp : K₀≤4*p) :
    K₀*(K₀-2) + 2*(K₀-2*p)*(4*p-K₀)+7 ≤ 8*(μ+2) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.cap.2
  have hc := h.chords.2 t ht.symm
  have hx := rimGapBudget (q+2+2*t)
  rw [show q+2+2*t+1=q+3+2*t by omega] at hx
  have hv := twiceChoose p
  rw [show K₀-2=2*b+q by omega,show K₀-2*p=q+2+2*t by omega]
  have hh := congrArg ((q+2+2*t) * ·) (Nat.sub_add_cancel hp)
  subst K₀ b
  grind

theorem RimCase.totalFloor (h : RimCase c F q b η G C x f p w μ E)
    (hp : 2*b+q+2≤4*p) : (2*b+q+2)*(2*b+q)+7≤8*(μ+2) := by
  have := h.largeFloor rfl hp
  rw [show 2*b+q+2-2=2*b+q by omega] at this
  omega

theorem RimCase.enoughRows (h : RimCase c F q b η G C x f p w μ E)
    (hp : 2*b+q+2≤4*p) (hb : 5≤b) : 4≤w := by
  have := h.totalFloor hp
  have := h.max
  have := h.account.1
  have := h.cap.2
  apply Nat.le_of_not_gt;intro hw
  have h₁ := Nat.mul_le_mul (h.cap.2) (show w≤3 by omega)
  have h₂ := Nat.mul_le_mul (show 2*b+2≤2*b+q+2 by omega) (show 2*b≤2*b+q by omega)
  have h₃ := Nat.mul_le_mul_left b hb
  grind

theorem RimCase.excludeQuad (h : RimCase c F q b η G C x f p w μ E)
    (hb : 5≤b) (hD : rimWidth q b η≤b*(2*b+q))
    (hf : Quadruple F a d k) : False := by
  have h₀ := h.low (by omega)
  have hp : 2*b+q+2≤4*p := by omega
  have h₁ := h.totalFloor hp
  have h₂ := h.quad hf (h.enoughRows hp hb)
  have hs := h.toNoPairCase.params.2.1
  have h₃ := h.interpolate (k:=4) (a:=2*b+q+2) (d:=0) (by omega) (by omega)
  have h₄ := Nat.mul_le_mul_left (2*b+q+2) hD
  have h₅ := Nat.mul_le_mul_left b h₁
  grind

theorem RimCase.firstLine (h : RimCase c F q b η G C x f p w μ E)
    :
    2*b*w+2*(μ+2)≤rimWidth q b η+2*E ∧ 2*b*(w-1)<rimWidth q b η := by
  obtain ⟨hq,_,he,_,_⟩ := h.toNoPairCase.params
  have hW := h.space.1
  have hn := h.space.2.1
  have hx := widthFormula (b:=b) hq (by omega : η≤1)
  have h₀ := h.toNoPairCase.palette.2.2
  have h₁ := h.account.2
  have hs := splitExact (by omega : b≤n)
  have ht := splitExact (by omega : b≤n-1)
  have h₂ := twiceChoose (b+1)
  have h₃ := twiceChoose (2*b+q+2)
  have h₄ := congrArg (b * ·) (h.space.2.1)
  have h₅ := congrArg (b * ·) (Nat.sub_add_cancel (show 1≤n by omega))
  have h₆ := congrArg (b * ·) (Nat.sub_add_cancel (show 1≤w by omega))
  grind


theorem RimCase.eightException (h : RimCase c F 8 16 η G C x f p w μ E)
    (hf : Quadruple F a d k) : False := by
  have hη : η=1 := by have := h.toNoPairCase.params;omega
  subst η
  have hW := h.firstLine
  rw [show rimWidth 8 16 1=648 by decide] at hW
  have hm := h.max
  have h₀ := h.account.1
  have hp := h.cap.2
  by_cases h' : 4*p≤43
  · have hh := h.chords.1 h'
    have h₁ := Nat.mul_le_mul_left p (show w≤21 by omega)
    have hw : w≤20 := by omega
    have h₂ := Nat.mul_le_mul_left p hw
    omega
  have h₁ := h.totalFloor (by omega)
  have h₂ := h.quad hf (h.enoughRows (by omega) (by omega))
  omega

theorem RimCase.sevenHigh (h : RimCase c F 7 14 η G C x f p w μ E)
    (hf : Quadruple F a d k) (hp : 10≤p) : False := by
  have hη : η=1 := by have := h.toNoPairCase.params;omega
  subst η
  have hW := h.firstLine
  rw [show rimWidth 7 14 1=504 by decide] at hW
  have h₁ := h.largeFloor rfl (by omega)
  have h₂ := h.quad hf (h.enoughRows (by omega) (by omega))
  have h₃ := h.cap.2
  have := h.account.1
  have := h.space.1
  rw [Nat.mul_assoc 2 (2*14+7+2-2*p)] at h₁
  have h₄ := Nat.mul_le_mul (show 9≤2*14+7+2-2*p by omega) (show 3≤4*p-(2*14+7+2) by omega)
  omega

end
end MixedForest
