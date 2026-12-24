import MixedForest.ComparisonTable

/-! # The alternative Hall comparison for intermediate family sizes -/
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

/-- Inputs x and y are six times the prices and family sizes. -/
def sideLine (q t x y : Nat) :=
  10*(2*(4*q+2)+x)*(y+18)<3*x*lamp q t+720

theorem sideRange {X Y : Nat}
    (hc : 39*X≤10*X*Y)
    (h₁ : sideLine q t₁ (α+X*t₁) (β+Y*t₁))
    (h₂ : sideLine q t₂ (α+X*t₂) (β+Y*t₂))
    (hl : t₁≤t) (hu : t≤t₂) :
    sideLine q t (α+X*t) (β+Y*t) := by
  have hh := Nat.sub_add_cancel hc
  have hv := bend
    (a:=10*X*Y-39*X)
    (b:=10*((2*(4*q+2)+α)*Y+X*(β+18)))
    (c:=10*(2*(4*q+2)+α)*(β+18)) (d:=3*α*(105*q+85)+720)
    (e:=39*α+3*X*(105*q+85)) (l:=t₁) (u:=t₂)
    (by have := congrArg (fun i=>i*t₁*t₁) hh;unfold sideLine lamp at h₁;grind)
    (by have := congrArg (fun i=>i*t₂*t₂) hh;unfold sideLine lamp at h₂;grind)
    hl hu
  have := congrArg (fun i=>i*t*t) hh
  unfold sideLine lamp;grind

theorem sideJoin {x x₁ x₂ a u : Nat}
    (h₁ : sideLine q t x₁ (a*x₁+u))
    (h₂ : sideLine q t x₂ (a*x₂+u))
    (hl : x₁≤x) (hu : x≤x₂) :
    sideLine q t x (a*x+u) := by
  unfold sideLine at *
  have := bend (a:=10*a) (b:=10*(2*(4*q+2)*a+u+18))
    (c:=10*(2*(4*q+2))*(u+18)) (d:=720) (e:=3*lamp q t)
    (l:=x₁) (u:=x₂) (by grind) (by grind) hl hu
  grind

theorem sideBegin (hq : 40≤q) : sideLine q t (6*q) (12*q) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold sideLine lamp;grind

theorem sideKink (hq : 40≤q) (ht : t≤q) : sideLine q t (6*q+3*t) (12*q+6*t) := by
  apply sideRange (X:=3) (Y:=6) _ _ _ (Nat.zero_le _) ht
  · decide
  all_goals obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold sideLine lamp;grind

theorem sideLast (hq : 40≤q) (ht : t≤q) : sideLine q t (10*q) (16*q+3*t) := by
  have := sideRange (X:=0) (Y:=3) (q:=q) (α:=10*q) (β:=16*q)
    (by decide) (by obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold sideLine lamp;grind)
    (by obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold sideLine lamp;grind)
    (Nat.zero_le _) ht
  simpa using this

theorem sideOther (hq : 40≤q) (ht : q≤t) : sideLine q t (9*q) (18*q) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold sideLine lamp;grind

theorem sideUse {x₀ : Nat} (hq : 40≤q) (hη : η≤1) (ht : 4*q+t=2*b) (hj : j₀≤b+q)
    (hv : x₀≤6*k) (hh : sideLine q t x₀ (6*j₀)) :
    otherCap q b η (crossRows q b η) k j₀ := by
  have he : 10*(6*j₀+18)≤3*lamp q t := by unfold lamp;omega
  have hu : sideLine q t (6*k) (6*j₀) := by
    have := Nat.mul_le_mul_right (6*k-x₀) he
    have := congrArg (·*(6*j₀+18)) (Nat.sub_add_cancel hv)
    have := congrArg (·*lamp q t) (Nat.sub_add_cancel hv)
    unfold sideLine at *;grind
  unfold otherCap
  have := Nat.mul_le_mul_left k (lampBound (by omega) hη ht)
  unfold sideLine at hu
  have := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<2*b)
  grind


theorem sideEarly (hq : 40≤q) (hη : η≤1) (ht : 4*q+t=2*b) (hj : j₀≤b+q)
    (hl : 2*q≤j₀) (hx : t≤q ∧ 3*j₀≤3*(b-q)+5*q ∨ q≤t ∧ j₀≤3*q) :
    otherCap q b η (crossRows q b η) (slotPrice j₀ (b-q)) j₀ := by
  have h₁ : sideLine q t (6*q) (2*(6*q)+0) := by
    rw [show 2*(6*q)+0=12*q by omega];exact sideBegin hq
  have hc : 3*j₀≤6*slotPrice j₀ (b-q) := by unfold slotPrice;omega
  rcases hx with ⟨hu,hj'⟩|⟨hu,hj'⟩
  · have hm := sideKink hq hu
    by_cases hh : j₀≤2*(b-q)
    · apply sideUse hq hη ht hj hc
      rw [show 6*j₀=2*(3*j₀)+0 by omega]
      apply sideJoin h₁ (x₂:=6*q+3*t) _ (by omega) (by omega)
      rwa [show 2*(6*q+3*t)+0=12*q+6*t by omega]
    have hx' : 6*(j₀-(b-q))≤6*slotPrice j₀ (b-q) := by unfold slotPrice;omega
    apply sideUse hq hη ht hj hx'
    rw [show 6*j₀=1*(6*(j₀-(b-q)))+6*(b-q) by omega]
    apply sideJoin (x₁:=6*q+3*t) (x₂:=10*q) _ _ (by omega) (by omega)
    · rwa [show 1*(6*q+3*t)+6*(b-q)=12*q+6*t by omega]
    rw [show 1*(10*q)+6*(b-q)=16*q+3*t by omega]
    exact sideLast hq hu
  apply sideUse hq hη ht hj hc
  rw [show 6*j₀=2*(3*j₀)+0 by omega]
  apply sideJoin h₁ (x₂:=9*q) _ (by omega) (by omega)
  rw [show 2*(9*q)+0=18*q by omega];exact sideOther hq hu

end
end MixedForest
