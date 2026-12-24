import MixedForest.WideLinks

/-! # Finite sufficient tests on one and the same hub cut -/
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

variable {lo hi γ θ : Nat}

def protectScan (q b η m ξ D : Nat) :=
  decide (b+q+7≤m ∧ D+16≤2*m ∧ D+5<m+2*(b+η-4)) &&
    eachBelow (D/(b-2)+1) fun k =>
      decide (5+k≤m ∧ residualNeed η k<ξ+(b-2)*k ∧
        (guardLoss b m k≤D → 8+k≤m ∧ residualNeed η k+15<ξ+guardLoss b m k))

theorem protectScan.ok (hb : 3≤b) (h : protectScan q b η m ξ D=true) :
    Protection q b η m ξ D := by
  unfold protectScan at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : ∀ k,(b-2)*k≤D → 5+k≤m ∧ residualNeed η k<ξ+(b-2)*k ∧
      (guardLoss b m k≤D → 8+k≤m ∧ residualNeed η k+15<ξ+guardLoss b m k) := by
    intro k hk
    have hi := (Nat.le_div_iff_mul_le (show 0<b-2 by omega)).mpr
      (show k*(b-2)≤D by rw [Nat.mul_comm];exact hk)
    exact of_decide_eq_true (eachBelow.atIndex h.2 (m:=k) (by omega))
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,fun k hk => ⟨(hh k hk).1,(hh k hk).2.1⟩,?_⟩
  intro k hk
  exact (hh k (by unfold guardLoss at hk;omega)).2.2 hk

instance {M : Nat} : Decidable (seedRoom M m ξ E) := by unfold seedRoom;infer_instance
instance : Decidable (centerLine q m ξ ℓ γ θ E) := by unfold centerLine;infer_instance
instance : Decidable (rowPass q b m ξ ℓ γ θ lo hi k) := by unfold rowPass;infer_instance

def segmentScan (q b η m ξ ℓ γ θ lo hi : Nat) :=
  decide (2*q+freeDepth b q≤m-4 ∧ seedRoom (b+η-1) m ξ lo ∧
    seedRoom (b+η-1) m ξ hi ∧ 5*ℓ+γ<lo+θ ∧ hi<ξ+q*(m-4-freeDepth b q+1) ∧
    centerLine q m ξ ℓ γ θ lo ∧ centerLine q m ξ ℓ γ θ hi) &&
    eachBelow (b+q) fun j => decide (rowPass q b m ξ ℓ γ θ lo hi (j+1))

theorem segmentScan.ok (h : segmentScan q b η m ξ ℓ γ θ lo hi=true) :
    Segment q b η m ξ ℓ γ θ lo hi := by
  unfold segmentScan at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩,ht⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  intro j hj hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact of_decide_eq_true (eachBelow.atIndex ht (m:=j) (by omega))

def quickCap (b η m : Nat) := min (2*m-16) (m+2*(b+η-4)-6)

def coverScan (q b η m ξ ℓ γ θ hi D : Nat) :=
  protectScan q b η m ξ D &&
    (decide (hi≤ξ+D) || segmentScan q b η m ξ ℓ γ θ (ξ+D+1) hi)

theorem coverScan.ok (hb : 3≤b) (h : coverScan q b η m ξ ℓ γ θ hi D=true) :
    Coupled q b η m ξ ℓ γ θ hi D := by
  unfold coverScan at h
  rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨protectScan.ok hb h.1,h.2.imp_right segmentScan.ok⟩


def bidPairs : List (Nat × Nat) :=
  [(1,1),(2,1),(1,2),(5,3),(9,2),(8,3),(11,3),(4,3)]

def selectedBids (q b d : Nat) :=
  (bidPairs.map fun (a,b) => (a,b,0)) ++
    (if b<3*q ∧ d≤2 then bidPairs.map fun (a,b) => (a,b,1) else [])

def settled (n q b η ℓ d p w : Nat) :=
  let m:=n-b
  let ξ:=advance n q b η+2+η
  let xs:=selectedBids q b d
  let γ:=clipped n q b η ℓ d p w 1 (withheld ℓ p b w) xs
  let hi:=shortCeiling n q b η ℓ d p w xs
  let test:=coverScan q b η m ξ (ℓ-p-b) γ (withheld ℓ p b w) hi
  test (quickCap b η m) || (decide (q=2) && test (2*(b-1)))

theorem Scene.unsettled (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
    (he : evenCount F≤2) (hq : 2≤q) (hp : 1≤p) :
    settled n q b η C.length d p w≠true := by
  have hb : 3≤b := by have := h.params;omega
  unfold settled
  dsimp only
  intro ht
  rw [Bool.or_eq_true,Bool.and_eq_true] at ht
  rcases ht with ht|⟨_,ht⟩
  · exact h.gateImpossible (xs:=selectedBids q b d) he hq hp (coverScan.ok hb ht)
  · exact h.gateImpossible (xs:=selectedBids q b d) he hq hp (coverScan.ok hb ht)

end
end MixedForest
