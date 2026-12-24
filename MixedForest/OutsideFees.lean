import MixedForest.BothRims

/-! # The exact off-cycle allowance in the small interval -/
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

def altOutside (q b ℓ v d p : Nat) :=
  if p=0 then (d+1)*v/2
  else if d=1 then
    p*v+(if ℓ<3*p then 0 else if b<3*q ∧ ℓ<4*p then 1 else v/2)
  else if p≤ℓ/4 then p*v+(d+1)*(v-1)/2
  else (max (2*(ℓ/4)+d+1) (2*p+if ℓ<3*p then 0 else 1))*v/2

namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀

theorem alignedPrice (hδ : δ=0 ∨ sparseRich G (verts C) W)
    (hb : 4*p≤k) (he : 2*(d+1)≤k) (hl : 2≤d → 4*(C.length/4)+2*(d+1)≤k)
    (hp : 4*p+2≤k ∨ 4*C.length+6≤3*k ∨ 3*p>C.length ∨
      (0<δ ∧ 4*(C.length/4)+2≤k)) :
    4*away R C≤k*(n-C.length)+4*δ := by
  have ht := a₀.lengths
  have hh : Rates G (verts C) W (fun i => 4*card (into G (verts C) i)) d k 4 δ := by
    refine ⟨hδ,?_,?_,?_,?_,?_⟩
    · intro h;apply a₀.toShortWindow.shallow;have := a₀.height;omega
    · intro y hy;have := a₀.top hy;omega
    · intro hd y hy hn
      have hz : card (into G (verts C) y)=0 := by
        apply Nat.eq_zero_of_not_pos
        intro hv
        obtain ⟨i,hi,ha⟩ := cardPos hv
        exact hn ⟨i,hi,ha⟩
      omega
    · intro hd y hy hn
      have := hl hd
      unfold highRow at hn
      omega
    intro i j hi hj hij _ hk
    have := a₀.top hi;have := a₀.top hj
    have := a₀.band.pair i j hi hj hij
    unfold highRow at hk
    rcases hp with hp|hp|hp|hp
    · omega
    · omega
    · omega
    omega
  have hs := hh.sum a₀.band ht.1 ((contactTally G a₀.separation).mul 4)
  have he' := Nat.mul_le_mul_right (card (outside S)) he
  rw [Nat.mul_assoc] at he'
  have hv := a₀.lift.external
  rw [a₀.price.2,show n-C.length=card W+card (outside S) by omega,Nat.mul_add k]
  omega



theorem volume :
    2*away R C ≤ 2*p*(n-C.length)+(d+1)*(n-C.length-if 0<p then 1 else 0) := by
  have hl := a₀.lengths
  have hm := a₀.lift.external
  have hh := contactsMax (G:=G) (k:=p) a₀.separation (fun _ hy => a₀.top hy)
  have he := Nat.mul_le_mul_left p (Nat.le_add_right (card W) (card (outside S)))
  rw [a₀.price.2,show n-C.length=card W+card (outside S) by omega]
  rw [Nat.mul_assoc]
  split
  · have : 1≤card W := by have := removeOneCard (a₀.chosen (by omega));omega
    have := a₀.band.cost W (fun _ h => h) this
    rw [show card W+card (outside S)-1=card W-1+card (outside S) by omega,Nat.mul_add (d+1),Nat.mul_sub,Nat.mul_one]
    omega
  rw [Nat.sub_zero,Nat.mul_add (d+1)]
  by_cases hv : 0<card W
  · have := a₀.band.cost W (fun _ h => h) hv
    have := Nat.mul_le_mul_left (d+1) (Nat.sub_le (card W) 1)
    omega
  have := emptyCount G (show card W=0 by omega)
  omega

theorem offBound :
    away R C≤altOutside q b C.length (n-C.length) d p := by
  have hl := a₀.lengths
  unfold altOutside
  by_cases hp : p=0
  · have hh := a₀.volume
    simp [hp] at hh ⊢
    omega
  rw [ite_eq_right hp]
  by_cases hd : d=1
  · rw [ite_eq_left hd]
    by_cases h₁ : C.length<3*p
    · rw [ite_eq_left h₁]
      have := a₀.alignedPrice (δ:=0) (k:=4*p) (.inl rfl) (by omega) (by omega)
        (by omega) (.inr (.inr (.inl h₁)))
      rw [Nat.mul_assoc 4 p] at this;omega
    rw [ite_eq_right h₁]
    by_cases h₂ : b<3*q ∧ C.length<4*p
    · rw [ite_eq_left h₂]
      have := a₀.alignedPrice (δ:=1) (k:=4*p) (.inr (a₀.noTwo h₂.1 (by omega)))
        (by omega) (by omega) (by omega) (.inr (.inr (.inr (by omega))))
      rw [Nat.mul_assoc 4 p] at this;omega
    rw [ite_eq_right h₂]
    have := a₀.alignedPrice (δ:=0) (k:=4*p+2) (.inl rfl) (by omega) (by omega)
      (by omega) (.inl (by omega))
    rw [Nat.add_mul,Nat.mul_assoc 4 p] at this;omega
  rw [ite_eq_right hd]
  by_cases hh : p≤C.length/4
  · rw [ite_eq_left hh]
    have := a₀.volume
    rw [ite_eq_left (show 0<p by omega),Nat.mul_assoc] at this;omega
  rw [ite_eq_right hh]
  let v := max (2*(C.length/4)+d+1) (2*p+if C.length<3*p then 0 else 1)
  have hu : 4*p≤2*v ∧ 2*(d+1)≤2*v ∧ 4*(C.length/4)+2*(d+1)≤2*v ∧
      (4*p+2≤2*v ∨ 3*p>C.length) := by unfold v;split <;> omega
  have hr := a₀.alignedPrice (k:=2*v) (δ:=0) (.inl rfl) hu.1 hu.2.1 (fun _ => hu.2.2.1)
    (hu.2.2.2.imp_right (fun ht => .inr (.inl ht)))
  rw [Nat.mul_assoc 2 v] at hr
  change _≤v*_/2
  omega
end Contour

end
end MixedForest
