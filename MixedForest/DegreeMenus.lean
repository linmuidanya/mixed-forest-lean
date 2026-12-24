import MixedForest.FiniteFees

/-! # Two checks for the minimum-degree condition -/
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

variable {fee loss slice width alloc j₀ margin W₀ center added : Nat}

theorem Tariff.descend (h : Tariff ℓ d p w limit unit shift α β γ δ)
    (hw : t≤w) : Tariff ℓ d p t limit unit shift α β γ δ := by
  have hu : touchCap ℓ p t≤touchCap ℓ p w := by unfold touchCap;omega
  have hg := Nat.mul_le_mul_left β hu
  refine ⟨h.1,by have:=h.2.1;omega,h.2.2.1,?_,?_⟩
  · intro ht
    have hh:=h.2.2.2.1 ht
    have := Nat.mul_le_mul_left (2*β)
      (by omega : min (ℓ/4) (touchCap ℓ p t)≤min (ℓ/4) (touchCap ℓ p w))
    omega
  have hb (j : Nat) (hh : BridgeTest ℓ p w limit unit shift α β γ j) :
      BridgeTest ℓ p t limit unit shift α β γ j := by
    have := Nat.mul_le_mul_left j (by omega : p-touchCap ℓ p w≤p-touchCap ℓ p t)
    have := Nat.mul_le_mul_left β (by unfold bridgeCap;omega :
      bridgeCap ℓ p t j≤bridgeCap ℓ p w j)
    unfold BridgeTest at *;omega
  intro ht
  obtain ⟨h₀,h₁,h₂⟩ := h.2.2.2.2 ht
  exact ⟨hb _ h₀,hb _ h₁,hb _ h₂⟩

def available (q b d δ : Nat) := δ=0 ∨ b<3*q ∧ d≤2

def tilt (q b ℓ p : Nat) := 4*q+2-3*(ℓ-p-b)

def dTest (q b η ℓ d p w δ save : Nat) : Prop :=
  let T:=4*q+2
  let base:=8*q+5
  let v:=tilt q b ℓ p
  let α:=T*(base-2-η)
  let β:=min (v*(base-2-η)) (v*base-T)
  if δ≤save then Tariff ℓ d p w b 1 1 T v T δ
  else T≤v*base ∧ Tariff ℓ d p w b 1 1 α β α δ

instance : Decidable (dTest q b η ℓ d p w δ k) := by unfold dTest;infer_instance
instance : Decidable (available q b d δ) := by unfold available;infer_instance

theorem dTest.smaller (h : dTest q b η ℓ d p w δ k) (ht : t≤w) :
    dTest q b η ℓ d p t δ k := by
  simp only [dTest] at *
  split at * <;> grind [Tariff.descend]

theorem baseDiscount {T v e a : Nat} (he : 2+η<e) (hE : e≤E) (hδ : δ≤1)
    (ha : α=T*(e-2-η)) (hb : β=min (v*(e-2-η)) (v*e-T)) (hh : T≤v*e)
    (hg : α*a+β*(2+η)≤β*E+α*δ) : T*a≤v*E := by
  have h₁ : β≤v*(e-2-η) := by omega
  have h₂ : β+T≤v*e := by omega
  let J:=e-2-η
  have hj : J+2+η=e := by unfold J;omega
  have hl : 0<J := by omega
  have ha' : α=T*J := ha
  have h₃ := Nat.mul_le_mul_right (E-e) (show β≤v*J from h₁)
  have := Nat.mul_le_mul_left α hδ
  have := Nat.mul_le_mul_left J h₂
  have := congrArg (β*·) hj
  have := congrArg (β*·) (Nat.sub_add_cancel hE)
  have := congrArg (fun i => v*J*i) (Nat.sub_add_cancel hE)
  apply Nat.le_of_mul_le_mul_left _ hl
  simp only [ha'] at *
  grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem fromTilt (hh : (4*q+2)*Γ≤tilt q b ℓ p*E+(4*q+2)*a₀) :
    3*E≤(4*q+2)*r := by
  have ht := h.cycle;have hv:=h.width;have hd:=h.span
  have hx : 3*(ℓ-p-b)+tilt q b ℓ p=4*q+2 := by have:=h.robust;unfold tilt;omega
  have := congrArg (·*E) hx
  have := Nat.mul_le_mul_left (4*q+2) h.first
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<ℓ-p-b)
  grind

theorem fromDirect (hh : dTest q b η ℓ d p w δ k)
    (hu : k≤a₀) (hδ : δ≤1) (ha : available q b d δ) : 3*E≤(4*q+2)*r := by
  apply h.fromTilt
  simp only [dTest] at hh
  split at hh
  · rename_i ht
    have := h.across hh ha
    have := Nat.mul_le_mul_left (4*q+2) (Nat.le_trans ht hu)
    grind
  have h' := baseDiscount (by have:=h.many;have:=h.parity;omega : 2+η<8*q+5)
    (Nat.le_of_lt h.base) hδ rfl rfl hh.1 (h.across hh.2 ha)
  omega
end Strip

end
end MixedForest
