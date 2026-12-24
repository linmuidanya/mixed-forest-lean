import MixedForest.WideBudget

/-! # An absolute charge on both boundaries in the large-budget range -/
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

theorem wideTariff (hp : 64≤p) (h₀ : ℓ≤2*p+7) (hw : w≤7) (hd : d≤6) (hs : ℓ+d≤2*p+8) :
    Tariff ℓ d p w p 2 0 8 1 9 0 := by
  unfold Tariff BridgeTest bridgeCap touchCap lightFee
  split <;> simp only [Nat.one_mul, Nat.mul_zero,Nat.mul_one] <;> omega

theorem deepUpper (hw : w≤κ) :
    deepAllowance κ w m ≤ κ*κ+m*(κ/2) := by
  have hl := Nat.mul_le_mul (show m-κ-w-1≤m by omega) (Nat.min_le_right (κ-w) (κ/2))
  have hs := twiceChoose (κ-w)
  have hu : w*w+(w+w)*(κ-w)+(κ-w)*(κ-w)=κ*κ := by
    have := congrArg (fun t => t*t) (Nat.sub_add_cancel hw)
    grind
  unfold deepAllowance
  rw [Nat.min_eq_left hw];omega

theorem coreSmall (hp : b≤p) (hw : 2*p+w≤ℓ) (hℓ : ℓ≤2*b+q+1) :
    coreTerms ℓ b p w m ≤ (q+1)/2*m + (q+1)*(q+1) := by
  have ht := deepUpper (m:=m-(p-b)) (show w≤ℓ-p-b-(p-b) by omega)
  have := Nat.mul_le_mul_right m (show p-b+(ℓ-p-b-(p-b))/2≤(q+1)/2 by omega)
  have := Nat.mul_self_le_mul_self (show ℓ-p-b-(p-b)≤q+1 by omega)
  have := Nat.mul_le_mul_right ((ℓ-p-b-(p-b))/2) (show m-(p-b)≤m by omega)
  unfold coreTerms
  dsimp only
  grind

theorem wideBalance (hn : ℓ≤n) (hb : b≤p) (hl : ℓ=2*p+κ)
    (h₁ : 8*splitValue n b+8*(p*(n-ℓ))+16 ≤
      8*splitValue n p+8*E+5*κ*κ+9)
    (h₂ : 8*D+E≤p*(n-ℓ)) (hk : κ≤7) (hp : p≤b+3) :
    8*D ≤ 3*(n-b)+30 := by
  have hi := splitSum (a:=b) (b:=p-b) (n:=n) (by omega)
  rw [Nat.add_sub_of_le hb] at hi
  have := splitExact (show p-b≤n-b by omega)
  rw [Nat.mul_assoc 5] at h₁
  have := Nat.mul_self_le_mul_self hk
  have := Nat.mul_le_mul_right (n-b) (show p-b≤3 by omega)
  omega


def largeLimit (q m : Nat) := (q+1)/2*m+(q+1)*(q+1)+(3*m+30)/8


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem wideSurcharge (hq : q≤6) (hb : 64≤b) :
    surcharge G R S W (unionV I B) ≤ (3*(n-b)+30)/8 := by
  have ht := h.wideContacts hq hb
  have hw := h.lengths
  have hs := h.trace.counts
  have he := h.reservePrice (by omega)
  have hc := h.trace.cost.chord
    (κ:=C.length-2*p) (by omega)
  have hr : splitValue n b+2+missing G (verts C)≤chooseTwo C.length+away R C := by
    unfold forcedPrice at he;omega
  have hy := comparisonShift (by omega : C.length=2*p+(C.length-2*p)) (by omega)
    (by omega) hr hc
  have hv := h.byOmega (α:=8) (β:=1) (δ:=0)
    (wideTariff (by omega) (by omega) (by omega) (by omega) (by omega)) (.inl rfl)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul] at hv
  have := wideBalance (by omega) ht (by omega) hy hv (by omega) (by omega)
  omega

theorem wideEstimates (hq : q≤6) (hb : 64≤b) :
    countIn R (outside L) ≤ largeLimit q (n-b) ∧
    countIn R (outside L) ≤ (q+1)*r + (3*(n-b)+30)/8 := by
  have ht := h.wideContacts hq hb
  have hw := h.lengths
  have hs := h.trace.counts
  have ha := h.wideSurcharge hq hb
  have hm := coreSmall ht (m:=n-b) (ℓ:=C.length) (w:=w) (q:=q) (by omega) (by omega)
  have := h.second (by omega)
  have := h.first
  have := contactsIn G (T:=W) (show inside I (unionV I B) from fun _ h=>.inl h)
  have := Nat.mul_le_mul_right r (show C.length-p-b≤q+1 by omega)
  unfold largeLimit;unfold surcharge at *;omega
end Scene

end
end MixedForest
