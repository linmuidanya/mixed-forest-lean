import MixedForest.SecondaryLine

/-! # Exclusion of both unbounded parameter ranges -/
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

theorem lampSpace (hq : 7≤q) (he : η≤1) (hb : 2*q≤b) :
    (2*b)*(17*q+4*((b-q)+3)) ≤ 4*crossRows q b η := by
  have ht : 4*q+(2*b-4*q)=2*b := by omega
  have h₁ := lampBound hq he ht
  have := Nat.mul_le_mul_left (2*b)
    (show 5*(17*q+4*((b-q)+3))≤lamp q (2*b-4*q) by unfold lamp;omega)
  grind

theorem slotSpace (hq : 7≤q) (he : η≤1) (hb : 2*q≤b) (hj : j₀≤b+q) :
    (2*b)*(j₀+3) ≤ crossRows q b η := by
  have h:=lampSpace hq he hb
  have := Nat.mul_le_mul_left (2*b) (show 4*(j₀+3)≤17*q+4*((b-q)+3) by omega)
  grind

theorem slotFromDouble {M : Nat} (hh : dblCap d M fee j₀ j₀)
    (hs : d*(j₀+3)≤M) (hk : j₀≤2*k) : firstCap d M fee k j₀ (1+η) := by
  have := Nat.mul_le_mul_left (2*k-j₀) hs
  have := congrArg (·*(d*(j₀+3))) (Nat.sub_add_cancel hk)
  have := congrArg (·*M) (Nat.sub_add_cancel hk)
  unfold dblCap at hh;unfold firstCap;grind

theorem slotBetween {M : Nat} (h₁ : dblCap d M fee t₁ t₁)
    (h₂ : firstCap d M fee t₂ (2*t₂) 1) (hl : t₁≤j₀) (hu : j₀≤2*t₂) :
    dblCap d M fee j₀ j₀ := by
  unfold dblCap at *
  unfold firstCap at h₂
  have := weakBend (a:=d) (b:=3*d) (c:=2*fee) (d:=2*d) (e:=M)
    (l:=t₁) (u:=2*t₂) (by grind) (by grind) hl hu
  grind

theorem slotLast {M : Nat} (h₁ : firstCap d M fee q m 1)
    (h₂ : d*(17*q+4*(m+3))≤4*M) (hl : 5*q≤3*k) (hu : k≤2*q) :
    firstCap d M fee k (k+m) (1+η) := by
  have h₃ : 4*k*k+17*q*q≤17*q*k := by
    have := Nat.mul_le_mul_right (2*q-k) hl
    have := congrArg (q*·) (Nat.sub_add_cancel hu)
    have := congrArg (k*·) (Nat.sub_add_cancel hu)
    have := Nat.mul_le_mul_left q hl
    grind
  have hh : q≤k := by omega
  have := Nat.mul_le_mul_left d h₃
  have := Nat.mul_le_mul_left (k-q) h₂
  have := congrArg (·*(d*q)) (Nat.sub_add_cancel hh)
  have := congrArg (·*(d*(m+3))) (Nat.sub_add_cancel hh)
  have := congrArg (·*M) (Nat.sub_add_cancel hh)
  unfold firstCap at *;grind

theorem slotAfter {M : Nat} (h₁ : firstCap d M fee m (2*m) 1)
    (h₂ : d*(17*q+4*(m+3))≤4*M) (hl : m≤k) (hu : k≤2*q) :
    firstCap d M fee k (k+m) (1+η) := by
  have hh : d*(k+2*m+3)≤M := by
    have := Nat.mul_le_mul_left d (show 4*(k+2*m+3)≤17*q+4*(m+3) by omega)
    grind
  have := Nat.mul_le_mul_left (k-m) hh
  have := congrArg (·*(d*(k+2*m+3))) (Nat.sub_add_cancel hl)
  have := congrArg (·*M) (Nat.sub_add_cancel hl)
  unfold firstCap at *;grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem offRays (hh : 40≤q ∨ 8*q≤b) : False := by
  have ht:=h.rayFirst hh
  have he : η≤1 := by have := h.parity;omega
  have hl:=h.long
  have hi := lampSpace h.many he hl
  apply h.restrict (h.degreeRay hh)
  refine ⟨ht,?_⟩
  intro j hj hl' hu
  have hq : 40≤q := by omega
  let t:=2*b-4*q
  have hB : 4*q+t=2*b := by unfold t;omega
  by_cases hx : t≤q ∧ 3*j≤3*(b-q)+5*q ∨ q≤t ∧ j≤3*q
  · exact .inr (sideEarly hq he hB hu hl' hx)
  apply Or.inl
  by_cases hb : t≤q
  · rw [Nat.min_eq_right (by omega)] at ht
    have ha := slotLast (η:=η) (k:=j-(b-q)) ht hi (by omega) (by omega)
    rw [show slotPrice j (b-q)=j-(b-q) by unfold slotPrice;omega]
    rwa [Nat.sub_add_cancel (show b-q≤j by omega)] at ha
  obtain ⟨h₁,h₂⟩ := h.rayMargin hq (by omega) (by omega)
  by_cases hw : j≤2*(b-q)
  · exact slotFromDouble (slotBetween h₁ h₂ (by omega) hw)
      (slotSpace h.many he hl hu) (by unfold slotPrice;omega)
  have ha := slotAfter (η:=η) (k:=j-(b-q)) h₂ hi (by omega) (by omega)
  rw [show slotPrice j (b-q)=j-(b-q) by unfold slotPrice;omega]
  rwa [Nat.sub_add_cancel (show b-q≤j by omega)] at ha
end Strip

theorem ShortWindow.bounded (h : ShortWindow c F q b η 𝒯 G C)
    (he : evenCount F≤2) (hq : 7≤q) :
    q<40 ∧ b<8*q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h'⟩ := h.integerStrip he hq
  have : ¬(40≤q ∨ 8*q≤b) := h'.offRays
  omega

end
end MixedForest
