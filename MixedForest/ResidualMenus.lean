import MixedForest.DegreeMenus

/-! # Integer slack and the two charged-column tests -/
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

def usesUp (b ℓ d p : Nat) :=
  b*(d*(2*ℓ+d)+4+2*chooseTwo p+2*p*(ℓ-2*p))

def granted (q b η ℓ d p w : Nat) :=
  p*(rimWidth q b η+2*b*d)+b*(d+gapLoss (ℓ-2*p) w+2*(p-b)+2)

def availableSlack (q b η ℓ d p w : Nat) :=
  (granted q b η ℓ d p w - usesUp b ℓ d p)/(2*b)

def omissionFloor (b ℓ p w : Nat) :=
  chooseTwo (ℓ-p-b)-chooseTwo (min w (ℓ-p-b))

def leastSlack (q b d : Nat) := if 2≤d ∨ 3*q≤b then 1 else 0

def unpaired (q b ℓ p : Nat) := min (7*tilt q b ℓ p/3) (2*tilt q b ℓ p+1)

def chargeTest (ℓ d p w δ unit s k : Nat) : Prop :=
  let α:=64*(s+δ-1)+1
  let β:=64*(k+1-δ)
  δ≤k ∧ Tariff ℓ d p w p unit 0 α β (α+β) δ

instance : Decidable (chargeTest ℓ d p w δ unit s k) := by unfold chargeTest;infer_instance

theorem weightedBelow {A : Nat} (he : σ≤s) (hδ : δ≤k)
    (hh : α*A+β≤β*σ+(α+β)*δ)
    (hα : α=64*(s+δ-1)+1) (hβ : β=64*(k+1-δ)) : A≤k := by
  apply Nat.le_of_not_gt;intro h
  have := Nat.mul_le_mul_left α h
  have hu : 0<α := by omega
  have := Nat.mul_le_mul_left β he
  have hl : β*(s+δ) < β+α*(k+1-δ) := by
    have hw := Nat.mul_le_mul_left β (show s+δ≤(s+δ-1)+1 by omega)
    subst α β
    grind
  have := congrArg (α*·) (Nat.sub_add_cancel (by omega : δ≤k+1))
  grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem credit :
    usesUp b ℓ d p≤granted q b η ℓ d p w ∧
    σ≤availableSlack q b η ℓ d p w ∧ leastSlack q b d≤σ ∧
    σ+omissionFloor b ℓ p w≤availableSlack q b η ℓ d p w+a₀ := by
  have h₁ := h.price;have h₂:=h.saved
  have hc := h.cycle;have hb:=h.long;have hq:=h.many
  have he : 0<2*b := by omega
  simp only [payment,show 2*b+q+2-d=ℓ by omega] at h₁ h₂
  have h₃ : usesUp b ℓ d p+2*b*σ≤granted q b η ℓ d p w := by
    unfold usesUp granted;grind
  have h₄ := h.sharp
  refine ⟨by omega,(Nat.le_div_iff_mul_le he).mpr (by rw [Nat.mul_comm];omega),
    by unfold leastSlack;split <;>omega,?_⟩
  have h₅ : omissionFloor b ℓ p w+chooseTwo (min w (ℓ-p-b))=chooseTwo (ℓ-p-b) :=
    Nat.sub_add_cancel (chooseMonotone (Nat.min_le_right _ _))
  have h₇ : σ+omissionFloor b ℓ p w-a₀≤availableSlack q b η ℓ d p w := by
    apply (Nat.le_div_iff_mul_le he).mpr
    have := congrArg (fun j => 2*b*j) h₅
    have hhi : usesUp b ℓ d p+2*b*(σ+omissionFloor b ℓ p w)≤granted q b η ℓ d p w+2*b*a₀ := by
      unfold usesUp granted;grind
    rw [Nat.mul_comm,Nat.mul_sub];omega
  omega

theorem trimmedDegree (hu : Γ≤unpaired q b ℓ p+a₀) : 3*E≤(4*q+2)*r := by
  have hx : 3*(ℓ-p-b)+tilt q b ℓ p=4*q+2 := by have:=h.robust;unfold tilt;omega
  have hf := h.first;have hb:=h.base
  unfold unpaired at hu
  by_cases hr : r≤6
  · have := Nat.mul_le_mul_left (ℓ-p-b) hr
    omega
  have := Nat.mul_le_mul_left (tilt q b ℓ p) (by omega : 7≤r)
  have := congrArg (·*r) hx
  grind
end Strip

end
end MixedForest
