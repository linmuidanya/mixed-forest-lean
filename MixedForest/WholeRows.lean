import MixedForest.Roof

/-! # Full contact sets and the price of the missing core pairs -/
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
variable {h0 π g0 ν α β γ k₀ : Nat}

def wholeRows (G : Graph n) (C : WalkList n) (W : VSet n) (b : Nat) : VSet n :=
  fun i => W i ∧ card (into G (verts C) i)=b

namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem completeRows :
    fullPrice q b C.length d * (n-C.length-card (wholeRows G C W b)) +
      2*unusedPrice G C b w≤2*roofCost n q b η C.length w := by
  let Y := diffV (outside (verts C)) (wholeRows G C W b)
  obtain ⟨hh,_,_,_,_,_,_,hf,_⟩ := h.prices.1
  have hi : inside (wholeRows G C W b) (outside (verts C)) :=
    fun _ h' => h.separation _ h'.1
  have ht := h.pricedRows (H:=G) hf (fun _ h => h)
    (h.lightNormal (wholeTrim G)) h.discount h.edge (Y:=Y) (diff_in _ _) (by
      intro i hi hy
      have hs := h.top hi
      have hn : card (into G (verts C) i)≠b := fun he => hy.2 ⟨hi,he⟩
      omega)
  have hs : card Y=n-C.length-card (wholeRows G C W b) := by
    have := cardSubtract hi;have := cardOutside (verts C);have := h.lengths
    unfold Y;omega
  rw [hs,←h.price.2,Nat.mul_assoc] at ht
  have hu := h.reservePrice (by omega)
  unfold roofCost circleAllowance comparisonRoom;omega

theorem wholeLower (_hk : k≤n-C.length)
    (h₁ : 2*roofCost n q b η C.length w <
      fullPrice q b C.length d * (n-C.length-k)+2*unusedPrice G C b w) :
    k<card (wholeRows G C W b) := by
  apply Nat.lt_of_not_ge;intro hn
  have := Nat.mul_le_mul_left (fullPrice q b C.length d)
    (show n-C.length-k≤n-C.length-card (wholeRows G C W b) by omega)
  have := h.completeRows;omega

theorem wholeThree (hw : 2≤w) : 3≤card (wholeRows G C W b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_⟩ := h.prices.1
  exact h.wholeLower (k:=2) (by have := h.limits;omega)
    (Nat.lt_of_lt_of_le (hh hw) (Nat.le_add_right _ _))

theorem wholeTwo (hu : deepMax b C.length w=2) :
    2≤card (wholeRows G C W b) := by
  have hl := h.limits
  unfold deepMax at hu
  have he := h.rotationBounds (by omega) (by omega)
  exact h.wholeLower (k:=1) (by omega) (Nat.lt_of_lt_of_le he.2.2.2.1 (Nat.le_add_right _ _))

theorem wholeFour (hw : 2≤w) (he : η=1)
    (hu : C.length=2*b+w ∨ 0<unusedPrice G C b w) :
    4≤card (wholeRows G C W b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hh,hf,_⟩ := h.prices.1
  apply h.wholeLower (k:=3) (by have := h.limits;omega)
  rcases hu with hu|hu
  · exact Nat.lt_of_lt_of_le (hh hw he hu) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le (hf hw he) (Nat.add_le_add_left (by omega) _)

theorem own : wholeRows G C W b x := ⟨h.chosen (by have := h.limits;omega),h.count.symm⟩

theorem fromRow (hy : wholeRows G C W b y) :
    ∃ I' B' w' L' r', Roof c F q b η 𝒯 G C R S W y f d (into G (verts C) y) I' B' w' L' r' := by
  have hy' : Peak G (allV n) C y :=
    ⟨trivial,h.separation _ hy.1,by rw [hy.2,h.count];exact h.peak.2.2⟩
  have ch : Contour c F q b η 𝒯 G C R S W y f b d :=
    { h.toContour with peak:=hy',count:=hy.2.symm }
  obtain ⟨A',I',B',w',L',r',hs⟩ := ch.selectCut
  have hf : A'=into G (verts C) y := hs.trace.anchor
  subst A'
  exact ⟨I',B',w',L',r',⟨hs,h.multiple,h.evens,h.few,h.little,Nat.le_refl _,Nat.le_succ _⟩,h.high⟩
end Roof

end
end MixedForest
