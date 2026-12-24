import MixedForest.ShortTests

/-! # The exact endpoints and all shorter-cycle contact counts -/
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

def rightHost (q b η : Nat) :=
  (chooseTwo (2*b+q+2)+chooseTwo (b+1)-η-1)/b+1

theorem NoPairCase.untilRight (h : NoPairCase c F q b η) : n≤rightHost q b η := by
  have hh := h.params
  have ht := h.palette
  have hf := splitExact (show b≤n-1 by omega)
  unfold rightHost
  apply Nat.le_trans (show n≤(n-1)+1 by omega)
  apply Nat.add_le_add_right
  refine (Nat.le_div_iff_mul_le (show 0<b by omega)).mpr ?_
  rw [Nat.mul_comm];omega

def circleAllowance (n q b η ℓ p w : Nat) :=
  chooseTwo ℓ + p*(n-ℓ) - comparisonRoom n q b η ℓ p w

def threeMarks (n q b η ℓ d p w : Nat) : Prop :=
  3≤q ∧ d=1 ∧ ℓ=2*p ∧ 8≤p ∧ 4≤n-ℓ ∧
    4*circleAllowance n q b η ℓ p w < 2*p*(n-ℓ-1)

def lastDesigns (_n q b _η ℓ _d p _w : Nat) : Prop :=
  q≤3 ∧ b≤13 ∧ b≤p ∧ p≤b+1 ∧ 2≤ℓ-2*b ∧ ℓ-2*b≤4

instance : Decidable (threeMarks n q b η ℓ d p w) := by unfold threeMarks;infer_instance
instance : Decidable (lastDesigns n q b η ℓ d p w) := by unfold lastDesigns;infer_instance

def cycleCell (n q b η ℓ d p w : Nat) : Bool :=
  decide (w=0 ∧ 2*p<ℓ) ||
  decide (chooseTwo ℓ + altOutside q b ℓ (n-ℓ) d p < comparisonRoom n q b η ℓ p w) ||
  decide (threeMarks n q b η ℓ d p w) || decide (lastDesigns n q b η ℓ d p w) ||
  settled n q b η ℓ d p w

def cyclePass (n q b η ℓ d p : Nat) : Bool :=
  let ht := chooseTwo ℓ + altOutside q b ℓ (n-ℓ) d p
  let s := forcedPrice n q b η
  let u := ℓ-2*p
  decide (ht<s) ||
    (decide (2≤p) && (decide (8*ht+max (8*u) ((u+1)*(u+1)) <
      8*s+8*chooseTwo p+8*p*u) ||
      decide (4*p≤ℓ+1 ∧ 2*ht+2*p+2<2*s+p*ℓ) ||
      eachBelow (min p u+1) (cycleCell n q b η ℓ d p)))

def cycleBand (q b η : Nat) : Bool :=
  eachBelow (rightHost q b η+1-leftHost q b) fun off =>
    eachBelow q fun i =>
      let ℓ := 2*b+q+1-i
      eachBelow (ℓ/2+1) (cyclePass (leftHost q b+off) q b η ℓ (i+1))

def cycleTable (q b : Nat) : Bool :=
  cycleBand q b 1 && (decide (b<2*q+2) || cycleBand q b 0)

def cycleTest (q : Nat) : Bool :=
  eachBelow (64-2*q) (fun j => cycleTable q (2*q+j))

def remainingDesign (n q b η ℓ d p w : Nat) : Prop :=
  threeMarks n q b η ℓ d p w ∨ lastDesigns n q b η ℓ d p w



namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem fromCell (he : evenCount F≤2) (hq : 2≤q) (hp : 2≤p)
    (h₀ : cycleCell n q b η C.length d p w=true) :
    remainingDesign n q b η C.length d p w := by
  have := h.reservePrice (by omega)
  have := h.offBound
  have := h.trace.positive (by omega)
  have hu := h.unsettled he hq (by omega)
  simp only [cycleCell,Bool.or_eq_true,decide_eq_true_eq,comparisonRoom] at h₀
  rcases h₀ with (((h₀|h₀)|h₀)|h₀)|h₀
  · omega
  · have := of_decide_eq_true h₀;omega
  · exact Or.inl h₀
  · exact Or.inr h₀
  · exact (hu h₀).elim

theorem fromPass (he : evenCount F≤2) (hq : 2≤q)
    (h₀ : cyclePass n q b η C.length d p=true) :
    remainingDesign n q b η C.length d p w := by
  have hl := h.lengths
  have hh : forcedPrice n q b η+missing G (verts C) ≤
      chooseTwo C.length+altOutside q b C.length (n-C.length) d p := by
    have := h.offBound
    have := h.price
    have := h.palette
    have hv := missingEq G (verts C)
    rw [hl.2.2.1] at hv
    unfold forcedPrice;omega
  simp only [cyclePass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨hp,h₀⟩ := h₀.resolve_left (by omega)
  have hw := h.trace.counts
  have hm := h.trace.cost.chord (κ:=C.length-2*p) (by omega)
  rcases h₀ with (h₀|h₀)|h₀
  · omega
  · have ht := h.trace.cost.lowChord hp (by omega);rw [hl.2.2.1] at ht;omega
  exact h.fromCell he hq hp (eachBelow.atIndex h₀ (by omega))

theorem remaining (he : evenCount F≤2) (hq : 2≤q) (ht : q≤6)
    (test : cycleTest q=true) :
    remainingDesign n q b η C.length d p w := by
  have hb := h.boundedHost he hq ht
  have hp := h.params
  have hl := h.lengths
  have h₀ := eachBelow.atIndex test (m:=b-2*q) (by omega)
  simp only [Nat.add_sub_of_le hp.2.1,cycleTable,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h₀
  have h₁ : cycleBand q b η=true := by
    rcases hp.2.2.1 with hx|⟨hx,hx'⟩
    · rw [hx];exact h₀.1
    rw [hx];exact h₀.2.resolve_left (by omega)
  have := h.afterLeft;have := h.untilRight
  have h₂ := eachBelow.atIndex h₁ (m:=n-leftHost q b) (by omega)
  have h₃ := eachBelow.atIndex h₂ (m:=d-1) (by omega)
  have h₄ := eachBelow.atIndex h₃ (m:=p) (by omega)
  simp only [show 2*b+q+1-(d-1)=C.length by omega,
    show d-1+1=d by omega,show leftHost q b+(n-leftHost q b)=n by omega] at h₄
  exact h.fromPass he hq h₄
end Scene

end
end MixedForest
