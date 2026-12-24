import MixedForest.NarrowPlate

/-! # Price and separation at the shortest remaining circumference -/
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

def smallBottom (n q b η ℓ d p w : Nat) : Prop :=
  let t := circleAllowance n q b η ℓ p w
  4≤p ∧ t≤1 ∧ t+3≤p ∧ 2≤d ∧
  8*(ℓ/4)+(d+1)*(5+3*t)≤8*p ∧ 2*ℓ+3*(t+1)<6*p ∧ 2*t+(d+1)<2*p ∧
  2*b+q+7≤n ∧ (w=1 ∨ (w=2 ∧ η=0 ∧ 6≤p ∧ t=0 ∧ p+q≤n-ℓ))

instance : Decidable (smallBottom n q b η ℓ d p w) := by
  unfold smallBottom;dsimp only;infer_instance

def bottomProbe : RateProbe := fun n q b η ℓ d p w =>
  decide (ℓ≠2*b+2 ∨ smallBottom n q b η ℓ d p w)

set_option maxHeartbeats 10000000 in
theorem bottomTwo : lastTest bottomProbe 2 0=true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem bottomThree : lastTest bottomProbe 3 0=true := by decide +kernel

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem floorPrice (hp : p=b) (hd : C.length=2*b+2) :
    smallBottom n q b η C.length d p w := by
  have hh : lastTest bottomProbe q 0=true := by
    have := h.multiple;have := h.few
    rcases (show q=2 ∨ q=3 by omega) with hx|hx
    · rw [hx];exact bottomTwo
    rw [hx];exact bottomThree
  exact (of_decide_eq_true (h.useLast (a:=0) hp hh)).resolve_left (fun e => e hd)

theorem sparseMain (hp : p=b) (hd : C.length=2*b+2) :
    0=countIn G W ∧ W=outside (verts C) ∧ rep c G ∧
    ∀i, W i → p≤card (into G (verts C) i)+circleAllowance n q b η C.length p w := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h.floorPrice hp hd
  let t := circleAllowance n q b η C.length p w
  have hs := h.lengths
  have hr : Rates G (verts C) W (fun i => 4*card (into G (verts C) i)) d (4*p) (5+3*t) 0 := by
    refine ⟨.inl rfl,fun _ => h.toShortWindow.shallow (by have := h.height;omega),
      fun i hi => Nat.mul_le_mul_left 4 (h.top hi),by omega,?_,?_⟩
    · intro _ i _ hh
      unfold highRow at hh
      unfold t;omega
    intro i j hi hj he _ _
    have := h.band.pair i j hi hj he
    unfold t;omega
  have hh := hr.sum h.band hs.1 ((contactTally G h.separation).mul 4)
  have hi : p*(n-C.length)=p*card W+p*card (outside S) := by
    rw [←Nat.mul_add,show n-C.length=card W+card (outside S) by omega]
  have hv : p*(n-C.length)≤away R C+t := by
    have := h.reservePrice (by omega)
    unfold t circleAllowance comparisonRoom
    omega
  have hprice := h.price.2
  have hx := h.lift.external
  rw [Nat.mul_zero,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 4] at hh
  have hz : card (outside S)=0 := by
    apply Nat.eq_zero_of_not_pos;intro hn
    have hb := Nat.mul_lt_mul_of_pos_right (show 2*t+(d+1)<2*p from h₆) hn
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 2 p] at hb
    have ht := Nat.mul_le_mul_left t hn
    rw [Nat.mul_one] at ht
    omega
  have hS : ∀i,S i := fun i => Classical.byContradiction (fun he => by
    have := hallCardPos (show outside S i from he);omega)
  have hsub : subgraph R G := fun e he => h.lift.agree e he ⟨hS _,hS _⟩
  have hg : R=G := by funext e;exact propext ⟨hsub e,h.lift.lift e⟩
  rw [hz,Nat.mul_zero] at hi
  rw [hz,Nat.mul_zero] at hx
  have hw : countIn G W=0 := by
    apply Classical.byContradiction;intro h'
    have hpos : 1≤countIn G W := by omega
    have hmajor : t=1 ∧ countIn G W=1 := by
      by_cases hr : t=0
      · rw [hr,Nat.zero_mul] at hh;omega
      have hh' : t=1 := by unfold t at *;omega
      rw [hh',Nat.one_mul] at hh
      omega
    obtain ⟨i,j,hi',hj,he'⟩ := someEdge hpos
    have hZ := h.band.pair i j hi' hj he'
    have hT := contacts_step G h.separation hi'
    have hj' : without W i j := ⟨hj,Ne.symm (adjNe he')⟩
    have hQ := contacts_step G (show apart (without W i) (verts C)
      from fun _ h' => h.separation _ h'.1) hj'
    have hM := contactsMax (G:=G) (k:=p)
      (show apart (without (without W i) j) (verts C) from fun _ h' => h.separation _ h'.1.1)
      (fun _ hi => h.top hi.1.1)
    have hF : p*card W=p*card (without (without W i) j)+p+p := by
      rw [←removeOneCard hi',←removeOneCard hj',Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨hw.symm,?_,hg ▸ h.lift.full,?_⟩
  · rw [h.extra];funext i;apply propext;exact ⟨And.right,fun hv => ⟨hS _,hv⟩⟩
  intro i hi'
  have hs' := contacts_step G h.separation hi'
  have hc := contactsMax (G:=G) (k:=p)
    (show apart (without W i) (verts C) from fun _ h' => h.separation _ h'.1)
    (fun _ hi => h.top hi.1)
  have hT : p*card W=p*card (without W i)+p := by
    rw [←removeOneCard hi',Nat.mul_add,Nat.mul_one]
  change _≤_+t
  omega

end LastScene

end
end MixedForest
