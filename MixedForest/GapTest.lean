import MixedForest.ResidualMenus

/-! # Checking a particular number of gaps -/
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

def discounted (q b d : Nat) (f : Nat → Bool) : Bool :=
  f 0 || (decide (b<3*q ∧ d≤2) && f 1)

theorem discounted.applies {f : Nat → Bool} (hh : discounted q b d f=true) :
    ∃ δ, available q b d δ ∧ δ≤1 ∧ f δ=true := by
  simp only [discounted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.elim (fun h => ⟨0,.inl rfl,by decide,h⟩)
    (fun h => ⟨1,.inr h.1,Nat.le_refl _,h.2⟩)

def gPass (q b η ℓ d p w avail : Nat) :=
  let t:=omissionFloor b ℓ p w
  let k:=unpaired q b ℓ p
  let save:=leastSlack q b d+t-avail
  discounted q b d (fun δ =>
    decide (dTest q b η ℓ d p w δ save) ||
    (decide (avail+2*δ≤k+t+1) &&
     decide (Tariff ℓ d p w p 1 0 1 1 2 δ)) ||
    decide (chargeTest ℓ d p w δ 1 avail (k+save)))

def oPass (q b η ℓ d p w avail cap : Nat) :=
  let den:=2*b
  let z:=directCore den (crossRows q b η) (p-b) (ℓ-p-b-(p-b)) w
  let price:=(cap-z)/den
  decide (z≤cap) &&
    (decide ((d+5)*(rimWidth q b η+den*d)/(2*den) ≤ price) ||
      discounted q b d (fun δ => decide (chargeTest ℓ d p w δ 2 avail price)))

def atGap (q b η ℓ d p w cap : Nat) (hg he : Bool) :=
  let V:=availableSlack q b η ℓ d p w
  decide (usesUp b ℓ d p > granted q b η ℓ d p w ∨ V<leastSlack q b d) ||
    ((hg || gPass q b η ℓ d p w V) && (he || oPass q b η ℓ d p w V cap))


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem byG (hh : gPass q b η ℓ d p w (availableSlack q b η ℓ d p w)=true) :
    3*E≤(4*q+2)*r := by
  have hf:=h.credit
  have hu : leastSlack q b d+omissionFloor b ℓ p w-availableSlack q b η ℓ d p w≤a₀ := by omega
  simp only [gPass] at hh
  obtain ⟨δ,ha,hd,hg⟩ := discounted.applies hh
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
  rcases hg with (hx|⟨hx,hy⟩)|hx
  · exact h.fromDirect hx hu hd ha
  · have := h.succPrice hy ha
    apply h.trimmedDegree;omega
  have := weightedBelow hf.2.1 hx.1 (h.succPrice hx.2 ha) rfl rfl
  apply h.trimmedDegree;omega

theorem byO (hh : oPass q b η ℓ d p w (availableSlack q b η ℓ d p w) cap=true) :
    scaledCost n q b η E≤cap := by
  let z:=directCore (2*b) (crossRows q b η) (p-b) (ℓ-p-b-(p-b)) w
  have hb : 0<2*b := by have:=h.long;have:=h.many;omega
  simp only [oPass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hv : Ω≤(cap-z)/(2*b) := by
    rcases hh.2 with hx|hx
    · apply Nat.le_trans _ hx
      rw [Nat.le_div_iff_mul_le (by omega : 0<2*(2*b)),Nat.mul_comm]
      exact h.raw
    obtain ⟨δ,ha,_,hi⟩ := discounted.applies hx
    rw [decide_eq_true_eq] at hi
    exact weightedBelow h.credit.2.1 hi.1 (h.bothPrice hi.2 ha) rfl rfl
  rw [Nat.le_div_iff_mul_le hb,Nat.mul_comm] at hv
  have := h.fine
  unfold z at hv;omega

theorem useGap {hg he : Bool} (hcap : cap=feeAt q b η)
    (hd : hg=true → 3*E≤(4*q+2)*r)
    (hc : he=true → scaledCost n q b η E≤cap)
    (hs : atGap q b η ℓ d p w cap hg he=true) : False := by
  simp only [atGap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases hs with hx|⟨hw,hp⟩
  · have := h.credit;omega
  apply h.restrict (hw.elim hd h.byG)
  apply admitAt h.many h.long (by have := h.parity;omega)
  rw [←hcap];exact hp.elim hc h.byO

end Strip

end
end MixedForest
