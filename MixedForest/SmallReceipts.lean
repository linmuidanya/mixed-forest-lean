import MixedForest.CutInterval

/-! # One allowance for the omitted labels and the retained chords -/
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

def forcedPrice (n q b η : Nat) :=
  max (chooseTwo (2*b+q+2)) (splitValue n b+η)+2

def withheld (ℓ p b w : Nat) :=
  chooseTwo (ℓ-p-b)-chooseTwo (min w (ℓ-p-b))

def rimCredit (ℓ p b w : Nat) :=
  w*min w (ℓ-p-b-(p-b))+w*(ℓ-2*p-w)-oddRimTax (ℓ-2*p) w

def unusedPrice (G : Graph n) (C : WalkList n) (p w : Nat) :=
  missing G (verts C)-rimFloor (C.length-2*p) p w

theorem EndsCharge.missBudget (hc : EndsCharge G S A I B p)
    (hw : card (diffV I B)=w) (hs : card S=2*p+κ)
    (hp : 1≤p) (hu : inside U (diffV S I)) :
    rimFloor κ p w+missing G U ≤ missing G S + chooseTwo (min w (card U)) := by
  have ht : inside (diffV B I) (diffV S I) := fun _ hh => ⟨hc.inJ _ hh.1,hh.2⟩
  have hg : noCross G (diffV B I) (diffV B I) := fun _ _ hi hj => hc.other _ _ hi.1 hj.1
  have ht' := missOverlap G ht hu
  have h' := missingEq G (diffV B I)
  rw [hg.insideZero,←reverseGap (hc.left.trans hc.right.symm),hw] at h'
  rw [←reverseGap (hc.left.trans hc.right.symm),hw] at ht'
  have := hc.plainRim hw hs
  have := hc.retainedBill hw hs hp
  have : missing G U≤missing G S := missesContained _ (fun _ h => (hu _ h).1)
  unfold rimFloor at *
  omega

namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem reservePrice (hp : 1≤p) :
    rimFloor (C.length-2*p) p w+unusedPrice G C p w=missing G (verts C) ∧
    forcedPrice n q b η+missing G (verts C)≤chooseTwo C.length+away R C := by
  have hh := h.lengths
  have hu := h.trace.cost.retainedBill h.trace.breaks
    (show card (verts C)=2*p+(C.length-2*p) by omega) hp
  have := h.price
  have := h.palette
  have hl := missingEq G (verts C)
  rw [hh.2.2.1] at hl
  unfold unusedPrice forcedPrice
  omega

theorem centreRefund (hp : 1≤p) :
    countIn R (outside L)+withheld C.length p b w ≤
      (C.length-p-b)*r+surcharge G R S W I+
        min (withheld C.length p b w) (unusedPrice G C p w) := by
  have hi := h.first
  have ht := h.lengths
  have hl := h.trace.cost.missBudget h.trace.breaks
    (show card (verts C)=2*p+(C.length-2*p) by omega) hp
    (U:=omitted C I L) (diff_in _ _)
  have hm := missingEq G (omitted C I L)
  rw [h.indices] at hl hm
  unfold withheld unusedPrice
  omega

theorem boundaryRefund (hp : 1≤p) :
    countIn R (outside L)+rimCredit C.length p b w ≤
      coreTerms C.length b p w (n-b)+surcharge G R S W (unionV I B)+
        min (rimCredit C.length p b w) (unusedPrice G C p w) := by
  have hi := h.second hp
  have hu := h.secondRebate hp
  have ht := h.lengths
  have hl := h.trace.rimCount h.peak hp (show C.length=2*p+(C.length-2*p) by omega)
  unfold rimCredit unusedPrice
  omega

theorem rawSurplus (hp : 1≤p) :
    unusedPrice G C p w ≤ chooseTwo C.length+
      altOutside q b C.length (n-C.length) d p -
        (forcedPrice n q b η+rimFloor (C.length-2*p) p w) := by
  have := h.reservePrice hp
  have := h.offBound
  omega
end Scene

end
end MixedForest
