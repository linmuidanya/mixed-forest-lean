import MixedForest.ContactLines

/-! # Forcing a contact above the heavy-row threshold -/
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

theorem uniformChord {l : Nat} (hc : l=2*p+κ) (hk : 6≤κ)
    (h : 8*chooseTwo p+8*p*κ≤8*μ+max (8*κ) ((κ+1)*(κ+1))) :
    12*l*p ≤ 8*μ+16*p*p+(l+1)*(l+1) := by
  rw [Nat.max_eq_right (show 8*κ≤(κ+1)*(κ+1) by
    have := Nat.mul_le_mul_left κ hk;grind)] at h
  subst l;have := twiceChoose p;grind

namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀

theorem contactFrame : ∃ A I B, A=into G (verts C) x ∧ I=forward f A ∧
    EndsCharge G (verts C) A I B p := by
  have hl := a₀.lengths
  obtain ⟨_,B,_,_,_,he⟩ := a₀.orbit.charge a₀.peak (by omega)
      (A:=into G (verts C) x) rfl rfl
  rw [←a₀.count] at he
  exact ⟨_,_,B,rfl,rfl,he⟩

theorem intermediate (hq : 7≤q) (hk : k≤4*b) (h₁ : 2*p+6≤C.length)
    (hc : 4*away R C≤k*(n-C.length))
    (hv : middleLine C.length d (plusWidth q b d) (12*p) (3*k)) : False := by
  obtain ⟨A,I,B,_,_,he⟩ := a₀.contactFrame
  have ht := a₀.lengths
  have hl := uniformChord (l:=C.length) (κ:=C.length-2*p) (p:=p) (by omega)
    (by omega) (he.chord (by omega))
  have hs := a₀.scaled hq hk hc
  unfold middleLine at hv
  grind

theorem high (hq : 7≤q) : C.length+2*(d+1)<4*p := by
  have ht := a₀.lengths
  have hb := a₀.params.2.1
  have hv := fiveSigns (l:=C.length) hq hb ht.1 ht.2.1 ht.2.2.2.2.1
  apply Nat.lt_of_not_ge;intro hu
  by_cases hl : 4*p≤C.length
  · obtain ⟨A,I,B,_,_,he⟩ := a₀.contactFrame
    have hr := hv.low (μ:=missing G (verts C)) (by unfold plusWidth;omega) hl
      (fun hp => by
        have hh := he.lowChord hp (by omega)
        rw [ht.2.2.1] at hh
        exact hh)
    have hw := a₀.scaled hq (k:=4*max p 1+bandCost d)
      (by unfold bandCost;split <;>omega) a₀.rough
    omega
  apply a₀.intermediate hq _ _ _ (hv.middle ht.1 (Nat.lt_of_not_ge hl) hu)
  · split <;>omega
  · omega
  by_cases hd : d=1
  · have hr := a₀.rough
    rw [ite_eq_left hd,Nat.max_eq_left (by omega)] at hr
    rw [ite_eq_left hd];exact hr
  rw [ite_eq_right hd]
  exact a₀.middle

theorem higher (hq : 7≤q) (hd : 2≤d ∨ 3*q≤b) : C.length+3<3*p := by
  have ht := a₀.lengths
  have hb := a₀.params.2.1
  have hv := fiveSigns (l:=C.length) hq hb ht.1 ht.2.1 ht.2.2.2.2.1
  have h₀ := a₀.high hq
  apply Nat.lt_of_not_ge;intro hu
  apply a₀.intermediate hq _ _ _ (hv.far hd h₀ hu)
  · split <;>omega
  · omega
  split
  · rename_i h
    rw [Nat.mul_assoc 4 p]
    exact Nat.mul_le_mul_left _ (a₀.sharp h₀ h)
  have hr := a₀.middle
  rw [Nat.max_eq_right (by omega)] at hr
  exact hr
end Contour

end
end MixedForest
