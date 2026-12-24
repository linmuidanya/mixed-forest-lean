import MixedForest.Scene

/-! # The local price table for a contact row or a bridge -/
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

def touchCap (l p w : Nat) := min p (1+(l-2*p+w)/2)
def bridgeCap (l p w j : Nat) := min ((2*l)/3) (2*p-j*(p-touchCap l p w))

def lightFee (d : Nat) := if d=1 then 1 else d+1

def BridgeTest (l p w limit unit shift α β γ j : Nat) :=
  α*(unit*j)+β*bridgeCap l p w j+γ ≤ 2*(β*limit)+β*(shift*j)

def Tariff (l d p w limit unit shift α β γ δ : Nat) : Prop :=
  γ*(d+1)+2*β*shift ≤ 2*β*limit ∧
  α*unit+β*touchCap l p w ≤ β*limit+β*shift ∧
  (d=1 → γ≤β*limit) ∧
  (2≤d ∨ δ≠0 →
    2*β*(l/4)+lightFee d*γ ≤ 2*β*limit ∧
    2*α*unit+2*β*min (l/4) (touchCap l p w)+lightFee d*γ ≤
      2*β*limit+2*β*shift) ∧
  (δ=0 → BridgeTest l p w limit unit shift α β γ 0 ∧
    BridgeTest l p w limit unit shift α β γ 1 ∧
    BridgeTest l p w limit unit shift α β γ 2)

instance {l d p w limit unit shift α β γ δ : Nat} :
    Decidable (Tariff l d p w limit unit shift α β γ δ) := by
  unfold Tariff BridgeTest;infer_instance

structure ContactBill (l p w limit unit shift a m r : Nat) : Prop where
  flag : a≤unit
  count : m≤p
  seats : r≤limit
  inCycle : r≤m
  touched : 0<a → m≤touchCap l p w ∧ r+shift≤m

namespace ContactBill
variable (hh : Tariff ℓ d p w limit unit shift α β γ δ)
    (h : ContactBill ℓ p w limit unit shift a₁ m₁ r₁)
include hh h

theorem basic : α*a₁+β*r₁≤β*limit := by
  by_cases ha : 0<a₁
  · have := hh.2.1
    obtain ⟨h₁,h₂⟩ := h.touched ha
    have := Nat.mul_le_mul_left α h.flag
    have := Nat.mul_le_mul_left β (Nat.le_trans h₂ h₁)
    grind
  rw [show a₁=0 by omega,Nat.mul_zero,Nat.zero_add];exact Nat.mul_le_mul_left β h.seats

theorem lite (ht : 2≤d ∨ δ≠0) (hc : 4*m₁≤ℓ) :
    2*(α*a₁+β*r₁)+lightFee d*γ ≤ 2*(β*limit) := by
  obtain ⟨h₁,h₂⟩ := hh.2.2.2.1 ht
  by_cases ha : 0<a₁
  · obtain ⟨hu,hv⟩ := h.touched ha
    have := Nat.mul_le_mul_left α h.flag
    have := Nat.mul_le_mul_left β (show r₁+shift ≤ min (ℓ/4) (touchCap ℓ p w) by omega)
    grind
  have := Nat.mul_le_mul_left β (show r₁≤ℓ/4 by have := h.inCycle;omega)
  rw [show a₁=0 by omega]
  grind

theorem bridge (h' : ContactBill ℓ p w limit unit shift a₂ m₂ r₂)
    (hδ : δ=0) (he : 3*(m₁+m₂)≤2*ℓ) :
    (α*a₁+β*r₁)+(α*a₂+β*r₂)+γ ≤ 2*(β*limit) := by
  obtain ⟨h₀,h₁,h₂⟩ := hh.2.2.2.2 hδ
  have hcap : touchCap ℓ p w≤p := Nat.min_le_left _ _
  suffices ∃ z,BridgeTest ℓ p w limit unit shift α β γ z ∧
      a₁+a₂≤unit*z ∧ r₁+r₂+shift*z≤bridgeCap ℓ p w z by
    obtain ⟨z,hz,ha,hr⟩ := this
    have := Nat.mul_le_mul_left α ha
    have := Nat.mul_le_mul_left β hr
    unfold BridgeTest at hz;grind
  have := h.inCycle;have := h'.inCycle
  have := h.count;have := h'.count
  have := h.flag;have := h'.flag
  by_cases hx : 0<a₁
  · have := h.touched hx
    by_cases hy : 0<a₂
    · have := h'.touched hy
      exact ⟨2,h₂,by omega,by unfold bridgeCap;omega⟩
    exact ⟨1,h₁,by omega,by unfold bridgeCap;omega⟩
  by_cases hy : 0<a₂
  · have := h'.touched hy
    exact ⟨1,h₁,by omega,by unfold bridgeCap;omega⟩
  exact ⟨0,h₀,by omega,by unfold bridgeCap;omega⟩
end ContactBill

end
end MixedForest
