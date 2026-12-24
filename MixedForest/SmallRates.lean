import MixedForest.AtRim
import MixedForest.FinalWindows

/-! # The remaining two budgets and the one-spare-label test -/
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

abbrev RateProbe := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def lastRatesCell (test : RateProbe) (n q b η ℓ d p w : Nat) : Bool :=
  decide (w=0 ∧ 2*p<ℓ) ||
  decide (chooseTwo ℓ + altOutside q b ℓ (n-ℓ) d p < comparisonRoom n q b η ℓ p w) ||
  settled n q b η ℓ d p w || test n q b η ℓ d p w

def lastBand (test : RateProbe) (q b η p : Nat) : Bool :=
  eachBelow (rightHost q b η+1-leftHost q b) fun off =>
    eachBelow q fun i =>
      let ℓ := 2*b+q+1-i
      decide (ℓ<2*p) ||
        eachBelow (min p (ℓ-2*p)+1)
          (lastRatesCell test (leftHost q b+off) q b η ℓ (i+1) p)

def lastTest (test : RateProbe) (q a : Nat) : Bool :=
  eachBelow (14-2*q) fun j =>
    let b := 2*q+j
    lastBand test q b 1 (b+a) && (decide (b<2*q+2) || lastBand test q b 0 (b+a))

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem useLast {test : RateProbe} (hp : p=b+a)
    (hh : lastTest test q a=true) : test n q b η C.length d p w=true := by
  have hv := h.params
  have := h.multiple
  have := h.little
  have hm := h.trace.counts
  have hl := h.lengths
  have h₀ := eachBelow.atIndex hh (m:=b-2*q) (by omega)
  simp only [Nat.add_sub_of_le hv.2.1,←hp,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h₀
  have h₁ : lastBand test q b η p=true := by
    rcases hv.2.2.1 with hx|⟨hx,hx'⟩
    · rw [hx];exact h₀.1
    rw [hx];exact h₀.2.resolve_left (by omega)
  have := h.afterLeft;have := h.untilRight
  have h₂ := eachBelow.atIndex h₁ (m:=n-leftHost q b) (by omega)
  have h₃ := eachBelow.atIndex h₂ (m:=d-1) (by omega)
  simp only [show 2*b+q+1-(d-1)=C.length by omega,
    show d-1+1=d by omega,show leftHost q b+(n-leftHost q b)=n by omega,
    Bool.or_eq_true,decide_eq_true_eq] at h₃
  have h₄ := eachBelow.atIndex (h₃.resolve_left (by omega)) (m:=w) (by omega)
  have hq : 1≤p := by omega
  have := h.reservePrice hq
  have := h.offBound
  have := h.trace.positive hq
  have hu := h.unsettled h.evens h.multiple (by omega)
  simp only [lastRatesCell,Bool.or_eq_true,decide_eq_true_eq,comparisonRoom] at h₄
  rcases h₄ with ((ha|ha)|ha)|ha
  · have := h.trace.positive hq ha.2;omega
  · have := of_decide_eq_true ha;omega
  · exact (hu ha).elim
  · exact ha
end LastScene

def confinedRate (q ℓ p w j : Nat) :=
  min (rowNeed (p+q) (2*q) j) (p-(1+(ℓ-2*p+w)/2))

def regularRate (q ℓ p w j : Nat) :=
  rowNeed (p+q) (2*q) j-(ℓ-2*p-w)

def billPass (n q b η ℓ d p w j ℓ' τ ν σ : Nat) : Prop :=
  let a := confinedRate q ℓ p w j
  let π := priceUnit d p ℓ' a (3*p-ℓ)
  RowFee ℓ' d p a (3*p-ℓ) 0 π ∧
    2*(circleAllowance n q b η ℓ p w + ν)+(π-2*regularRate q ℓ p w j)*(p-w) <
      π*(n-ℓ+(p-w)+1+σ-(j+τ)) +
        (2*regularRate q ℓ p w j-π)*(if σ=1 then p-w+2-j else 0)

instance : Decidable (billPass n q b η ℓ d p w k ℓ' τ ν σ) := by
  unfold billPass;dsimp only;infer_instance

def billOne (n q b η ℓ d p w j : Nat) : Prop :=
  if 2*p<ℓ then billPass n q b η ℓ d p w j ℓ 0 0 0
  else billPass n q b η ℓ d p w j ℓ 2 1 0 ∨
    (billPass n q b η ℓ d p w j 0 2 1 0 ∧
      ℓ/4+confinedRate q ℓ p w j≤p ∧ billPass n q b η ℓ d p w j ℓ 2 1 1)

instance : Decidable (billOne n q b η ℓ d p w k) := by unfold billOne;infer_instance

def spareBase (n q b η ℓ d p w : Nat) : Prop :=
  5≤p ∧ ℓ+2<3*p ∧ 4≤n-ℓ ∧
    (ℓ=2*p+w ∨ (ℓ=2*p+2 ∧ w=1 ∧ 3≤q ∧ d=1 ∧
      3*(circleAllowance n q b η ℓ p w+(n-ℓ)+2*(n-ℓ-1)) < ℓ*(n-ℓ-1))) ∧
    (ℓ=2*p → 2≤d ∧
      2*circleAllowance n q b η ℓ p w + (n-ℓ)*(d+1)+2*(n-ℓ-2)<(n-ℓ-2)*(2*p))

instance : Decidable (spareBase n q b η ℓ d p w) := by unfold spareBase;infer_instance

def spareRate : RateProbe := fun n q b η ℓ d p w =>
  decide (spareBase n q b η ℓ d p w) &&
    eachBelow (p+q-2) (fun i => decide (billOne n q b η ℓ d p w (i+3)))




set_option maxHeartbeats 10000000 in
theorem spareTwo : lastTest spareRate 2 1=true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem spareThree : lastTest spareRate 3 1=true := by decide +kernel
namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem spareTable (hp : p=b+1) :
    spareBase n q b η C.length d p w ∧
    ∀ j,3≤j → j≤p+q → billOne n q b η C.length d p w j := by
  have hh : lastTest spareRate q 1=true := by
    have := h.multiple
    have := h.few
    rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
    · exact spareTwo
    · exact spareThree
  have hu := h.useLast hp hh
  simp only [spareRate,Bool.and_eq_true,decide_eq_true_eq] at hu
  refine ⟨hu.1,?_⟩
  intro j hj hs
  have := eachBelow.atIndex hu.2 (m:=j-3) (by omega)
  rwa [show j-3+3=j by omega,decide_eq_true_eq] at this
end LastScene

end
end MixedForest
