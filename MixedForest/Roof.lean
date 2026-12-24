import MixedForest.TwinGap

/-! # The last two lengths and their row prices -/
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

structure Roof (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (R : Graph n) (S W : VSet n)
    (x : Fin n) (f : Fin n → Fin n) (d : Nat)
    (A I B : VSet n) (w : Nat) (L : VSet n) (r : Nat) : Prop extends
    LastScene c F q b η 𝒯 G C R S W x f b d A I B w L r where
  high : 2*b+2<C.length

def RoofExclusion : Prop :=
  ∀ {n F q b η} {c : Coloring n} {𝒯 G C R S W x f d A I B w L r},
    Roof c F q b η 𝒯 G C R S W x f d A I B w L r → False

theorem classification_iff_roof : MixedClassification ↔ RoofExclusion := by
  rw [classification_iff_equal]
  constructor
  · intro hh n F q b η c 𝒯 G C R S W x f d A I B w L r h;exact hh h.toLastScene
  intro hh n F q b η c 𝒯 G C R S W x f d A I B w L r h
  exact hh ⟨h,h.aboveFloor rfl⟩

def roofDiscount (b q : Nat) := if b<3*q then 1 else 0

def roofPair (q b ℓ : Nat) :=
  if b<3*q then 2*b-2*(ℓ/4) else 2*b-2*ℓ/3

def roofCost (n q b η ℓ w : Nat) :=
  circleAllowance n q b η ℓ b w+roofDiscount b q

def fullPrice (q b ℓ d : Nat) := priceUnit d b ℓ 1 (roofPair q b ℓ)

def roofBan (η w : Nat) := if w=1 then 0 else η

def deepMax (b ℓ w : Nat) := min (ℓ-2*b-w) ((ℓ-2*b)/2)

def roofRate (q b ℓ w j : Nat) :=
  let k := rowNeed (b+q) (2*q) j - min 1 (deepMax b ℓ w)
  max (min k (b-(1+(ℓ-2*b+w)/2))) (k-(if ℓ=2*b+w then 1 else 2))

def roofBase (n q b η ℓ d w : Nat) : Prop :=
  let v := circleAllowance n q b η ℓ b w
  let ρ := fullPrice q b ℓ d
  let D := roofCost n q b η ℓ w
  4≤b ∧ 3≤ℓ-2*b ∧ ℓ-2*b≤4 ∧ 0<w ∧ w≤ℓ-2*b ∧ d≤2 ∧ 4≤n-ℓ ∧
  RowFee ℓ d b 1 (roofPair q b ℓ) (roofDiscount b q) ρ ∧ 1≤ρ ∧
  (2≤w → 2*D<ρ*(n-ℓ-2)) ∧
  (2≤w → η=1 → ℓ=2*b+w → 2*D<ρ*(n-ℓ-3)) ∧
  (2≤w → η=1 → 2*D<ρ*(n-ℓ-3)+2) ∧
  (ℓ=2*b+4 → w≤2 → 3≤q ∧ d=1 ∧ 6≤b ∧ 2*D<ρ*(n-ℓ-1) ∧
    3*(4*v+4*(n-ℓ)+3*(n-ℓ-1)) < 2*ℓ*(n-ℓ-1)) ∧
  (1+(ℓ-2*b+w)/2<b ∨ (b=4 ∧ w=3 ∧ ℓ=11))

instance : Decidable (roofBase n q b η ℓ d w) := by
  unfold roofBase;dsimp only;infer_instance

def roofBill (n q b η ℓ d w j : Nat) : Prop :=
  let g := deepMax b ℓ w
  let k := rowNeed (b+q) (2*q) j
  let a := roofRate q b ℓ w j
  let π := priceUnit d b ℓ a (roofPair q b ℓ)
  let total := 2*(roofCost n q b η ℓ w + roofBan η w)
  RowFee ℓ d b a (roofPair q b ℓ) (roofDiscount b q) π ∧
    (total+(π-2*(k-g))*(b-w) < π*(n-ℓ+(b-w)+1-j) ∨
      (g=2 ∧ total+(π-2*(k-1))*(b-w) < π*(n-ℓ+(b-w)+1-j-2)))

instance : Decidable (roofBill n q b η ℓ d w k) := by unfold roofBill;dsimp only;infer_instance

def topRate : RateProbe := fun n q b η ℓ d _ w =>
  decide (ℓ≤2*b+2) || (decide (roofBase n q b η ℓ d w) &&
    eachBelow (b+q-2) (fun i => decide (roofBill n q b η ℓ d w (i+3))))

set_option maxHeartbeats 10000000 in
theorem roofTwo : lastTest topRate 2 0=true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem roofThree : lastTest topRate 3 0=true := by decide +kernel
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem prices :
    roofBase n q b η C.length d w ∧
    ∀ j,3≤j → j≤b+q → roofBill n q b η C.length d w j := by
  have hh : lastTest topRate q 0=true := by
    have := h.multiple
    have := h.few
    rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
    · exact roofTwo
    · exact roofThree
  have hu := h.useLast (a:=0) rfl hh
  simp only [topRate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨ha,hb⟩ := hu.resolve_left (by have := h.high;omega)
  refine ⟨ha,?_⟩
  intro j hj hs
  have := eachBelow.atIndex hb (m:=j-3) (by omega)
  rwa [show j-3+3=j by omega,decide_eq_true_eq] at this
end Roof

namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem limits : 4≤b ∧ 2*b+3≤C.length ∧ C.length≤2*b+4 ∧ 1≤w ∧
    w≤C.length-2*b ∧ d≤2 ∧ 4≤n-C.length := by
  have ht := h.prices.1
  unfold roofBase at ht;dsimp only at ht;omega

theorem discount : roofDiscount b q=0 ∨ b<3*q ∧ d≤2 := by
  have := h.limits;unfold roofDiscount;split <;> omega

theorem edge (i j) (hi : W i) (hj : W j) (he : adj G i j)
    (hs : roofDiscount b q=0 ∨ ¬highRow G (verts C) i ∧ ¬highRow G (verts C) j) :
    card (into G (verts C) i)+card (into G (verts C) j)+roofPair q b C.length≤2*b := by
  have := h.lengths
  have := h.top hi
  have := h.top hj
  have := h.band.pair i j hi hj he
  unfold roofDiscount highRow at hs
  unfold roofPair;split
  · simp only [ite_eq_left ‹b<3*q›] at hs;omega
  omega

theorem rotationBounds (hl : C.length=2*b+4) (hw : w≤2) :
    3≤q ∧ d=1 ∧ 6≤b ∧ 2*roofCost n q b η C.length w < fullPrice q b C.length d*(n-C.length-1) ∧
    3*(4*circleAllowance n q b η C.length b w+4*(n-C.length)+3*(n-C.length-1)) <
      2*C.length*(n-C.length-1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hr,_⟩ := h.prices.1
  exact hr hl hw
end Roof

end
end MixedForest
