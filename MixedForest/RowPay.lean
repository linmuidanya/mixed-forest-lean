import MixedForest.RowCost

/-! # Summing the same incidence prices over all exterior components -/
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

namespace Rates
variable (hr : Rates G A W ω d cap r δ)
include hr

theorem piece (h : TailBand G A W d) (hd : 1≤d) (ht : Tallied W Φ ω)
    (hi : inside X W) (hc : connected G X) :
    Φ X + r*countIn G X ≤ cap*card X+extraBridge G A X r δ := by
  obtain ⟨x,hx,hsel⟩ : ∃ x,X x ∧ (∀ y,X y → hot G A d y → hot G A d x) := by
    by_cases ht : ∃ x,X x ∧ hot G A d x
    · obtain ⟨x,hx,hx'⟩ := ht;exact ⟨x,hx,fun _ _ _ => hx'⟩
    obtain ⟨x,hx⟩ := hc.1
    exact ⟨x,hx,fun y hy hy' => (ht ⟨y,hy,hy'⟩).elim⟩
  let Y := without X x
  have hY : inside Y W := fun _ h => hi _ h.1
  have he := h.cost X hi (by have := removeOneCard hx;omega)
  have hc' := removeOneCard hx
  have hs : Φ X=Φ Y+ω x := ht.step _ hi _ hx
  have hS := hr.base x (hi _ hx)
  have hh : card Y+1=card X := hc'
  by_cases hot' : ∃ y,Y y ∧ hot G A d y
  · obtain ⟨y,hy,hy'⟩ := hot'
    have hx' := hsel y hy.1 hy'
    have hn : x≠y := Ne.symm hy.2
    have hb : 2*countIn G X+2*(d+1)≤(d+1)*card X+2 := by
      by_cases hd' : d=1
      · rw [hd'] at he ⊢; omega
      unfold hot at hx' hy';rw [ite_eq_right hd'] at hx' hy'
      exact bridgePrice h hi hx hy.1 hn hx' hy'
    have hxy := hr.near h hi hc hx hy.1 hn hx' hy'
    have hp := hr.paidEdge hi hx hy.1 hxy hx' hy'
    have hu : inside (without Y y) W := fun _ h => hY _ h.1
    have hL := ht.lightCost (cap:=cap) (r:=(d+1)*r) hu (by
      intro z hz
      apply hr.coldPrice hd (hu _ hz)
      intro hz'
      exact (hr.twoHot h hi hc hx hy.1 hn hx' hy' hz.1.1 hz').elim hz.1.2 hz.2)
    have hR : 2*countIn G X≤(d+1)*card (without Y y)+2 := by
      rw [←hh,←removeOneCard hy,Nat.mul_add (d+1),Nat.mul_add (d+1)] at hb
      simp only [Nat.mul_one] at hb;omega
    have := Nat.mul_le_mul_left r hR
    rw [←hh,←removeOneCard hy,hs,ht.step _ hY _ hy]
    grind
  have hL := ht.lightCost (cap:=cap) (r:=(d+1)*r) hY (by
    intro z hz
    exact hr.coldPrice hd (hY _ hz) (fun h' => hot' ⟨z,hz,h'⟩))
  have hR : 2*countIn G X≤(d+1)*card Y := by
    rw [←hh,Nat.mul_add (d+1),Nat.mul_one] at he;omega
  have := Nat.mul_le_mul_left r hR
  rw [←hh,hs]
  grind

theorem partAdd (hi : inside X W) (hy : inside Y X) :
    extraBridge G A Y r δ + extraBridge G A (diffV X Y) r δ ≤ extraBridge G A X r δ := by
  have hu : inside Y W := fun _ h => hi _ (hy _ h)
  have hv : inside (diffV X Y) W := fun _ h => hi _ h.1
  have h₁ : Rich G A Y → Rich G A X := by
    rintro ⟨x,y,hx,hy',ha,hb⟩;exact ⟨x,y,hy _ hx,hy _ hy',ha,hb⟩
  have h₂ : Rich G A (diffV X Y) → Rich G A X := by
    rintro ⟨x,y,hx,hy',ha,hb⟩;exact ⟨x,y,hx.1,hy'.1,ha,hb⟩
  unfold extraBridge
  rcases hr.once with h|h
  · simp [h]
  have hh := h Y (diffV X Y) hu hv (cutApart _ _)
  split <;> split <;> split <;> grind

theorem sumPart {T : VSet n} (h : TailBand G A W d) (hd : 1≤d) (ht : Tallied W Φ ω)
    (hi : inside T W) :
    Φ T+r*countIn G T≤cap*card T+extraBridge G A T r δ := by
  by_cases hz : ∃ x,T x
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨X,hX,hx⟩ := componentAt G hz
    have hl : card (diffV T X)<card T :=
      cardStrict (fun _ h => h.1) hz (fun hv => hv.2 hx)
    have hs := hr.piece h hd ht (fun _ h => hi _ (hX.1 _ h)) hX.2.1
    have hc := sumPart (T:=diffV T X) h hd ht (fun _ h => hi _ h.1)
    have hp := hr.partAdd hi hX.1
    obtain ⟨h1,h2⟩ := componentSplit hX
    rw [ht.split _ _ hi hX.1,h1,h2,Nat.mul_add r,Nat.mul_add cap]
    omega
  have h₀ : noCross G T T := fun _ y _ hy _ => hz ⟨y,hy⟩
  rw [h₀.insideZero,ht.zero _ hi hz];simp
termination_by card T

theorem sum (h : TailBand G A W d) (hd : 1≤d) (ht : Tallied W Φ ω) :
    Φ W+r*countIn G W≤cap*card W+r*δ := by
  have := hr.sumPart h hd ht (T:=W) (fun _ h => h)
  unfold extraBridge at this
  split at this <;> omega

end Rates


end
end MixedForest
