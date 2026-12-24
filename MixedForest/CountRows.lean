import MixedForest.ActualRooms

/-! # Charging an arbitrary specified set of outside rows -/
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

def within (A B : VSet n) : VSet n := fun x => A x ∧ B x

theorem within_in (A B : VSet n) : inside (within A B) A := fun _ h => h.1

theorem within_split (A B : VSet n) :
    card (within A B)+card (diffV A B)=card A := by
  have hh := cardSubtract (within_in A B)
  have : diffV A (within A B)=diffV A B := by
    funext i;apply propext;simp [diffV,within];grind
  rw [this] at hh;exact hh

theorem within_tally (W Y : VSet n) :
    Tallied W (fun X => card (within Y X)) (fun i => if Y i then 1 else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro X _ hn
    apply Nat.eq_zero_of_not_pos;intro hx
    obtain ⟨i,_,hi⟩ := cardPos hx
    exact hn ⟨i,hi⟩
  · intro X _ i hi
    by_cases hy : Y i
    · have he : within Y (without X i)=without (within Y X) i := by
        funext j;apply propext;simp only [within,without,and_assoc]
      rw [ite_eq_left hy,he]
      exact (removeOneCard (show within Y X i from ⟨hy,hi⟩)).symm
    have he : within Y (without X i)=within Y X := by
      funext j;apply propext;simp only [within,without];grind
    rw [ite_eq_right hy,he,Nat.add_zero]
  intro X V _ hv
  have he : diffV (within Y X) (within Y V)=within Y (diffV X V) := by
    funext j;apply propext;simp only [diffV,within];grind
  have hh := cardSubtract (show inside (within Y V) (within Y X)
    from fun _ h => ⟨h.1,hv _ h.2⟩)
  rw [he] at hh
  exact hh.symm

/-- Each charged row misses at least a contacts on the cycle. Two adjacent
   active rows jointly miss at least h0. The flag δ changes only the edge test. -/
def RowFee (ℓ d p a h0 δ π : Nat) : Prop :=
  δ≤1 ∧ π≤2*a ∧ π+(d+1)≤2*p ∧
  (2≤d → d+1+2*(ℓ/4)≤2*p ∧ π+(d+1)≤2*max a (p-ℓ/4)) ∧
  1≤h0 ∧ π+2≤2*max h0 a ∧ 2*π+2≤2*max h0 (2*a)

instance : Decidable (RowFee ℓ d p a h0 δ π) := by unfold RowFee;infer_instance

def toll (Y : VSet n) (G : Graph n) (C : WalkList n) (π : Nat) (i : Fin n) :=
  2*card (into G (verts C) i)+π*(if Y i then 1 else 0)

theorem rowCharge (h : RowFee ℓ d p a h0 δ π)
    (hi : k≤p) (hj : r≤p) (ht : k+r+h0≤2*p)
    {P Q : Prop} [Decidable P] [Decidable Q]
    (hp : P → k+a≤p) (hq : Q → r+a≤p) :
    2*k+π*(if P then 1 else 0)+(2*r+π*(if Q then 1 else 0))+2≤2*(2*p) := by
  unfold RowFee at h
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ] at hp hq ⊢ <;> omega



theorem fewerInto (A : VSet n) (i : Fin n) (hl : subgraph H G) :
    card (into H A i) ≤ card (into G A i) := by
  apply cardMono
  rintro j ⟨hj,e,he,he'⟩
  exact ⟨hj,e,he,hl _ he'⟩

namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀


/-- Price all the requested exterior rows, including rows in the other
    tight parts. Those parts have already paid for their crossing colors. -/
theorem pricedRows (h : RowFee ℓ d p a h0 δ π)
    (hl : subgraph H G)
    (hm : ∀i,W i → ¬highRow G (verts C) i → 4*card (into H (verts C) i)≤ℓ)
    (hb : δ=0 ∨ b<3*q ∧ d≤2)
    (he : ∀ i j,W i → W j → adj G i j →
      (δ=0 ∨ ¬highRow G (verts C) i ∧ ¬highRow G (verts C) j) →
      card (into G (verts C) i)+card (into G (verts C) j)+h0≤2*p)
    (hy : inside Y (outside (verts C)))
    (hx : ∀ i,W i → Y i → card (into H (verts C) i)+a≤p) :
    2*(partCost R S + countIn G W + contacts H W (verts C))+π*card Y ≤ 2*p*(n-C.length)+2*δ := by
  have hs := a₀.lengths
  have hi : Rates G (verts C) W (toll Y H C π) d (2*p) 2 δ := by
    refine ⟨hb.imp_right (fun h => a₀.noTwo h.1 h.2),?_,?_,?_,?_,?_⟩
    · intro hd;exact a₀.toShortWindow.shallow (by have := a₀.height;omega)
    · intro i hi
      have := Nat.le_trans (fewerInto _ _ hl) (a₀.top hi)
      unfold toll
      by_cases hv : Y i
      · have := hx i hi hv;simp [hv];unfold RowFee at h;omega
      simp [hv];omega
    · intro hd i hi hn
      have ht : card (into G (verts C) i)=0 := by
        apply Nat.eq_zero_of_not_pos;intro h'
        obtain ⟨j,hj,hij⟩ := cardPos h'
        exact hn ⟨j,hj,hij⟩
      have := fewerInto (verts C) i hl
      unfold toll RowFee at *
      split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
    · intro hd i hi hn
      have := hm i hi hn
      unfold toll
      have := h.2.2.2.1 hd
      by_cases hu : Y i
      · have := hx _ hi hu
        simp only [ite_eq_left hu,Nat.mul_one];omega
      simp only [ite_eq_right hu,Nat.mul_zero];omega
    intro i j hi hj he' _ hs'
    have ha := fewerInto (verts C) i hl
    have hb' := fewerInto (verts C) j hl
    exact rowCharge h (Nat.le_trans ha (a₀.top hi)) (Nat.le_trans hb' (a₀.top hj))
      (by have := he _ _ hi hj he' hs';omega) (hx _ hi) (hx _ hj)
  have ht := hi.sum a₀.band hs.1
    (((contactTally H a₀.separation).mul 2).add ((within_tally W Y).mul π))
  have hh : inside (diffV Y W) (outside S) := by
    intro i hi h'
    exact hi.2 (by rw [a₀.extra];exact ⟨h',hy _ hi.1⟩)
  have h₁ := within_split Y W
  have h₂ := cardMono hh
  have h₃ := Nat.mul_le_mul_right (card (outside S)) h.2.2.1
  have h₄ := Nat.mul_le_mul_left π h₂
  have h₅ := a₀.lift.external
  rw [show n-C.length=card W+card (outside S) by omega,
    ←h₁,Nat.mul_add π,Nat.mul_add (2*p)]
  rw [Nat.add_mul] at h₃
  omega
end Contour

end
end MixedForest
