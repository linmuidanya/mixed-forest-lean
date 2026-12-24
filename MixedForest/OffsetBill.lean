import MixedForest.SmallReceipts

/-! # Charging only the unspent part of the chord allowance -/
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

variable {α β θ y z h₁ J₀ ρ : Nat}

def comparisonRoom (n q b η ℓ p w : Nat) :=
  forcedPrice n q b η+rimFloor (ℓ-2*p) p w

def clipBill (α β δ θ y : Nat) :=
  δ+(β*y+(α-β)*min θ y)/α

theorem clipping (ha : 0<α) (he : α*z+β*E ≤ β*h₁+(α+β)*δ)
    (hl : E≤h₁+δ) (h : D+h₁+δ ≤ y+E) :
    z+min θ D ≤ clipBill α β δ θ y := by
  have hv := Nat.mul_le_mul_left β h
  have ht : min θ D≤D := Nat.min_le_right _ _
  have hu := Nat.mul_le_mul_left β ht
  have hh : α*z + β*D ≤ β*y+α*δ := by grind
  unfold clipBill
  by_cases h₀ : z+min θ D≤δ
  · exact Nat.le_trans h₀ (Nat.le_add_right _ _)
  rw [←Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le ha]
  have hf := congrArg (·*α) (Nat.sub_add_cancel (show δ≤z+min θ D by omega))
  have h₂ := Nat.mul_le_mul_right (min θ D) (show α≤β+(α-β) by omega)
  have h₃ := Nat.mul_le_mul_left (α-β) (show min θ D≤min θ y by omega)
  grind


/-- Unlike a signed surplus, the sum designating the clipping point must be
kept intact until the one-unit bridge correction has been applied. -/
def capReceipt (q b ℓ d p w unit θ base cost limit : Nat) :
    List (Nat × Nat × Nat) → Nat
  | [] => limit
  | (α,β,δ)::xs =>
    let rem := capReceipt q b ℓ d p w unit θ base cost limit xs
    if 0<α ∧ 0<β ∧ (δ=0 ∨ b<3*q ∧ d≤2) ∧
      Tariff ℓ d p w p unit 0 α β (α+β) δ then
      min rem (clipBill α β δ θ (base+δ-cost))
    else rem

def surchargeLimit (n q b η ℓ d p w θ : Nat) :=
  (d+5)*(n-ℓ-1)/2 + min θ (chooseTwo ℓ+altOutside q b ℓ (n-ℓ) d p -
    comparisonRoom n q b η ℓ p w)

def clipped (n q b η ℓ d p w unit θ : Nat) (xs : List (Nat × Nat × Nat)) :=
  capReceipt q b ℓ d p w unit θ (chooseTwo ℓ+p*(n-ℓ))
    (comparisonRoom n q b η ℓ p w) (surchargeLimit n q b η ℓ d p w θ) xs


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem offsetCap (hp : 1≤p) (hi : inside U (unionV I B))
    (hf : ∀ y,W y → card (into G U y)≤unit)
    (θ : Nat) (xs : List (Nat × Nat × Nat)) :
    surcharge G R S W U+min θ (unusedPrice G C p w) ≤
      clipped n q b η C.length d p w unit θ xs := by
  unfold clipped
  induction xs with
  | nil =>
    rw [capReceipt]
    have hi' := h.unweighted hp
    have ht := contactsIn G (T:=W) hi
    have := h.rawSurplus hp
    have hv := h.lengths
    have hw : 1≤n-C.length := by
      have := h.fits;have := h.params
      omega
    have he := congrArg ((d+5)*·) (Nat.sub_add_cancel hw)
    rw [Nat.mul_add,Nat.mul_one] at he
    unfold surchargeLimit comparisonRoom
    unfold surcharge at *
    omega
  | cons e xs ih =>
    obtain ⟨α,β,δ⟩ := e
    rw [capReceipt]
    dsimp only
    split
    · rename_i h₀
      obtain ⟨ha,hb,hδ,ht⟩ := h₀
      refine Nat.le_min.mpr ⟨ih,?_⟩
      have he := h.byLoss ht hδ hi hf
      have hl : away R C ≤ p*(n-C.length)+δ := by
        by_cases hw : δ≤surcharge G R S W U
        · have hh := Nat.mul_le_mul_left α hw
          apply Nat.le_of_mul_le_mul_left _ hb
          grind
        have hv := h.lengths
        have hm := contactsMax h.separation (fun _ hy => h.top hy)
        have hu := Nat.mul_le_mul_left p (show card W≤n-C.length by omega)
        unfold surcharge at hw
        rw [h.price.2];omega
      have := h.reservePrice hp
      exact clipping ha he hl (by unfold comparisonRoom;omega)
    · exact ih
end Scene


def shortCeiling (n q b η ℓ d p w : Nat) (xs : List (Nat × Nat × Nat)) :=
  coreTerms ℓ b p w (n-b)+clipped n q b η ℓ d p w 2 (rimCredit ℓ p b w) xs -
    rimCredit ℓ p b w

def smallGate (n q b η ℓ d p w D : Nat) (xs : List (Nat × Nat × Nat)) :=
  Coupled q b η (n-b) (advance n q b η+2+η) (ℓ-p-b)
    (clipped n q b η ℓ d p w 1 (withheld ℓ p b w) xs)
    (withheld ℓ p b w) (shortCeiling n q b η ℓ d p w xs) D


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem gateImpossible (he : evenCount F≤2) (hq : 2≤q)
    (hp : 1≤p) {xs : List (Nat × Nat × Nat)}
    (hc : smallGate n q b η C.length d p w D xs) : False := by
  refine h.coupled he hq h.lift.full h.cut.amount h.cut.low rfl ?_ ?_ hc
  · have hu := h.offsetCap (unit:=2) (U:=unionV I B) hp (fun _ h=>h)
      (fun _ hw => (h.trace.flagged h.peak (h.separation _ hw)).2.1)
      (rimCredit C.length p b w) xs
    have := h.boundaryRefund hp
    unfold shortCeiling;omega
  · have hu := h.offsetCap (unit:=1) (U:=I) hp (fun _ h=>.inl h)
      (fun _ hw => (h.trace.flagged h.peak (h.separation _ hw)).1)
      (withheld C.length p b w) xs
    have := h.centreRefund hp
    omega
end Scene

end
end MixedForest
