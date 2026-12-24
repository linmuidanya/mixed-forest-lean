import MixedForest.TwoRich

/-! # The omitted-mark balance at the actual host -/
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

def payment (q b η d p w σ τ : Nat) : Prop :=
  let l := 2*b+q+2-d
  let u := l-2*p
  b*(d*(2*l+d)+4+2*chooseTwo p+2*p*u+2*σ)≤
    p*(rimWidth q b η+2*b*d)+b*(d+gapLoss u w+2*(p-b)+2*τ)


namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀


theorem shallowExcess (hq : 7≤q) (he : δ=0 → 2≤d ∨ 3*q≤b) :
    away R C≤p*(n-C.length)+δ := by
  have hp := a₀.high hq
  have hl := a₀.lengths
  by_cases ht : 2≤d ∨ 3*q≤b
  · have := a₀.sharp hp (by have := a₀.higher hq ht;omega);omega
  have := a₀.priceBound (δ:=1) (k:=4*p)
    (.inr (a₀.noTwo (by omega) (by omega))) (by omega) (by omega) (by omega)
    (.inr (.inr (.inr (by omega))))
  rw [Nat.mul_assoc 4 p] at this;omega

theorem roundUp : 2*b*(n-C.length)≤rimWidth q b η+2*b*d+2*b := by
  obtain ⟨hq,hb,hη,hN,hn⟩ := a₀.params
  have hl := a₀.threshold
  unfold inBand at hl
  rw [a₀.budget,a₀.flag,hN,show b+2-2=b by omega,
    show 2*b+q+4-2=2*b+q+2 by omega] at hl
  have hs := splitExact (show b≤n-1 by omega)
  have hw := widthFormula (b:=b) hq (by omega : η≤1)
  have := twiceChoose (b+1)
  have := twiceChoose (2*b+q+2)
  have h := a₀.lengths
  have := congrArg (b*·) (show n-C.length+(2*b+q+2)=n-1+1+d by omega)
  grind

theorem balance :
    2*b*(p*(n-C.length))≤p*(rimWidth q b η+2*b*d)+2*b*additional c b q+2*b*(p-b) := by
  by_cases hh : p≤b
  · have := Nat.mul_le_mul_left p a₀.over
    have := Nat.mul_le_mul_right (additional c b q) hh
    grind
  have := Nat.mul_le_mul_left (p-b) a₀.roundUp
  have := Nat.mul_le_mul_left b a₀.over
  have hl := Nat.sub_add_cancel (show b≤p by omega)
  have := congrArg (·*(rimWidth q b η+2*b*d)) hl
  have := congrArg (·*(2*b*(n-C.length))) hl
  grind

theorem profit (hr : EndsCharge G (verts C) A I B p)
    (hw : card (diffV I B)=w) (hU : inside U (diffV (verts C) I))
    (he : away R C+σ ≤ p*(n-C.length)+τ) :
    payment q b η d p w (σ+missing G U) (τ+chooseTwo (min w (card U))) := by
  have ht := a₀.lengths
  have hh := hr.remainder (κ:=C.length-2*p) hw (by omega) hU
  have := a₀.balance
  have := Nat.mul_le_mul_left (2*b) he
  have := congrArg (b*·) a₀.actual
  have := Nat.mul_le_mul_left b hh
  unfold payment
  rw [show 2*b+q+2-d=C.length by omega]
  grind

theorem bound (hr : EndsCharge G (verts C) A I B p)
    (hw : card (diffV I B)=w) (he : away R C+σ ≤ p*(n-C.length)+τ) :
    payment q b η d p w σ τ := by
  have ht := a₀.lengths
  have hh := hr.orientedCost (κ:=C.length-2*p) hw (by omega)
  have := a₀.balance
  have := Nat.mul_le_mul_left (2*b) he
  have := congrArg (b*·) a₀.actual
  have := Nat.mul_le_mul_left b hh
  unfold payment
  rw [show 2*b+q+2-d=C.length by omega]
  grind
end Contour

end
end MixedForest
