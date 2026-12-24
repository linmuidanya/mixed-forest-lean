import MixedForest.Strip

/-! # A degree comparison for broad strips -/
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

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

variable {α β γ P₁ limit unit shift i₁ i₂ a₁ a₂ m₁ m₂ r₁ r₂ : Nat}

structure Prices (q b s d t α β : Nat) : Prop where
  main : α*(d+1) + 2*β ≤ 2*β*b
  plain : 2*α*(d+1)+β*s ≤ 2*β*b
  flagged : 2*α*(d+3)+β*s ≤ 2*β*b + 4*β
  doubly : 3*α+2*β*(s+2*t) ≤ 2*β*b
  single : 2*α+β*(s+t) ≤ β*b
  charge : α=4*q+2
  fit : β+3*(s+t)≤α

theorem Prices.good (h : Prices q b s d t α β) (hc : ℓ=2*b+s)
    (hs : 2*p+w≤ℓ) (ht : b≤p+t) :
    Tariff ℓ d p w b 1 1 α β α 0 := by
  have h₀ := h.doubly
  have h₁ := h.single
  have hm : touchCap ℓ p w≤ℓ-2*p+1 := by unfold touchCap;omega
  have hu : touchCap ℓ p w≤s+2*t+1 := by omega
  have hv : p+touchCap ℓ p w≤b+s+t+1 := by omega
  have := Nat.mul_le_mul_left β hu
  refine ⟨by have := h.main;grind,?_,?_,?_,?_⟩
  · grind
  · grind
  · intro h'
    rw [lightFee,ite_eq_right (by omega : d≠1)]
    have := Nat.mul_le_mul_left β (show 4*(ℓ/4)≤2*b+s by omega)
    have := Nat.mul_le_mul_left β (show 4*min (ℓ/4) (touchCap ℓ p w)≤2*b+s by omega)
    have := h.plain;have := h.flagged
    constructor <;> grind
  intro h'
  have hl : touchCap ℓ p w≤p := Nat.min_le_left _ _
  have i₀ : 3*bridgeCap ℓ p w 0≤4*b+2*s := by unfold bridgeCap;omega
  have i₁ : bridgeCap ℓ p w 1≤b+s+t+1 := by unfold bridgeCap;omega
  have i₂ : bridgeCap ℓ p w 2≤2*(s+2*t+1) := by unfold bridgeCap;omega
  have := Nat.mul_le_mul_left β i₀
  have := Nat.mul_le_mul_left β i₁
  have := Nat.mul_le_mul_left β i₂
  unfold BridgeTest;grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem degreeByRatio (hT : Tariff ℓ d p w b 1 1 α β α 0)
    (hα : α=4*q+2) (hβ : β+3*(ℓ-p-b)≤α) : 3*E≤(4*q+2)*r := by
  have hg := h.across hT (.inl rfl)
  have hf := h.first
  have hp : 0<ℓ-p-b := by have := h.width;have := h.span;have := h.cycle;omega
  apply Nat.le_of_mul_le_mul_left _ hp
  have := Nat.mul_le_mul_left α hf
  have := Nat.mul_le_mul_right E hβ
  subst α;grind

theorem degreeByPrices (hs : s+d=q+2) (ht : b≤p+t)
    (hh : Prices q b s d t α β) : 3*E≤(4*q+2)*r := by
  have hl := h.cycle
  exact h.degreeByRatio (hh.good (by omega) h.width ht) hh.charge (by have := hh.fit;omega)
end Strip


theorem interiorRates (hq : 40≤q) (hb : 2*q≤b)
    (hd : 1≤d) (hs : s+d=q+2) (ht : 9*t+1≤2*q) :
    Prices q b s d t (4*q+2) (4*q+2-3*(s+t)) := by
  let β := 4*q+2-3*(s+t)
  have hv : 3*(s+t)≤4*q+2 := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hβ : 38+1*u+9*v ≤ 3*β := by unfold β;omega
  refine ⟨?_,?_,?_,?_,?_,rfl,by omega⟩
  · have := Nat.mul_le_mul_right (158+4*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 158+4*u+0*v+1*(2)≤1*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (119+3*u+1*v) hβ
    have := Nat.mul_le_mul_left β (show 119+3*u+1*v+1*(s)≤1*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (123+3*u+1*v) hβ
    have := Nat.mul_le_mul_left β (show 123+3*u+1*v+1*(s)≤1*(2*b+4) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (386+10*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 386+10*u+0*v+9*(2*(s+2*t))≤9*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (272+7*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 272+7*u+0*v+9*(s+t)≤9*(b) by omega)
    unfold β at *;grind

theorem broadRates (hq : 7≤q) (hb : 8*q≤b)
    (hd : 1≤d) (hs : s+d=q+2) (ht : 10*t≤s) :
    Prices q b s d t (4*q+2) (4*q+2-3*(s+t)) := by
  let β := 4*q+2-3*(s+t)
  have hv : 3*(s+t)≤4*q+2 := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hβ : 36+7*u+33*v ≤ 10*β := by unfold β;omega
  refine ⟨?_,?_,?_,?_,?_,rfl,by omega⟩
  · have := Nat.mul_le_mul_right (110+16*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 110+16*u+0*v+1*(2)≤1*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (104+15*u+1*v) hβ
    have := Nat.mul_le_mul_left β (show 104+15*u+1*v+1*(s)≤1*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (108+15*u+1*v) hβ
    have := Nat.mul_le_mul_left β (show 108+15*u+1*v+1*(s)≤1*(2*b+4) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (464+68*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 464+68*u+0*v+5*(2*(s+2*t))≤5*(2*b) by omega)
    unfold β at *;grind
  · have := Nat.mul_le_mul_right (472+69*u+0*v) hβ
    have := Nat.mul_le_mul_left β (show 472+69*u+0*v+10*(s+t)≤10*(b) by omega)
    unfold β at *;grind

end
end MixedForest
