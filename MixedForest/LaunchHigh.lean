import MixedForest.Launch

/-! # Excluding the prescribed entrances from the terminal selection -/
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

theorem firstLabels (cost : Fin n → Nat) (h : k≤card A) :
    ∃ U, inside U A ∧ card U=k ∧ ∀ i, U i → ∀ j,diffV A U j → cost i≤cost j := by
  induction k generalizing A with
  | zero => exact ⟨emptyRows n,fun _ h => False.elim h,emptyRowsCard _,fun _ h => False.elim h⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := cardPos (S:=A) (by omega)
    obtain ⟨r,⟨x,hx,hr⟩,hm⟩ := natMinimum (fun r => ∃ i,A i ∧ cost i=r) ⟨_,z,hz,rfl⟩
    obtain ⟨U,hu,hk,he⟩ := ih (A:=without A x) (by have := removeOneCard hx;omega)
    refine ⟨plusRoot U x,?_,?_,?_⟩
    · rintro _ (rfl|hi)
      · exact hx
      exact (hu _ hi).1
    · rw [rootedCard (show ¬U x from fun h => (hu _ h).2 rfl),hk]
    rintro i (rfl|hi) j hj
    · rw [hr];exact hm _ ⟨j,hj.1,rfl⟩
    exact he i hi j ⟨⟨hj.1,fun h => hj.2 (.inl h)⟩,fun h => hj.2 (.inr h)⟩

def topStrong (G : Graph n) (S : VSet n) (ℓ : Nat) (x : Fin n) :=
  2*(card S-card (into G S x)) < card S - ℓ+1

theorem strongEnough (hi : topStrong G S ℓ i) (hj : topStrong G S ℓ j)
    (hl : ℓ≤card S) : ℓ≤card (shared G S i j) := by
  have := sharedSize G S i j;unfold topStrong at *;omega

theorem Launch.high (h : Launch G A S K B F J m q)
    (hq : 2≤q) (hl : ℓ=min (2*q) (card A-q)) (hr : r≤t) (hc : 2*r+ℓ≤card S+1)
    (ha : ∀ i,A i → t≤card (into G S i))
    (hb : ∀ i,B i → topStrong G S ℓ i)
    (h₁ : holes G A S < q*(card S-ℓ+1))
    (h₂ : holes G A S < card S+(2*q-2)*r)
    (h₃ : RowTest (holes G A S) (card S) (card A+q) (2*q) t ℓ) :
    copyIn G (F++J) := by
  have hh := h.floor
  have hsep := h.separate
  have h₀ := cardSubtract h.heads
  have hs := h.size
  obtain ⟨U,hu,hcard,hord⟩ := firstLabels (A:=diffV A B) (fun i => card (into G S i))
    (show 2*q≤card (diffV A B) by omega)
  have hU : inside U A := fun _ h => (hu _ h).1
  have htop (i) (hi : A i) (he : ¬U i) : topStrong G S ℓ i := by
    by_cases hi' : B i
    · exact hb _ hi'
    have hp := holesFloor (k:=card S-card (into G S i)) G hsep hU (by
      intro j hj
      have := hord j hj i ⟨⟨hi,hi'⟩,he⟩
      have := cardMono (show inside (into G S i) S from fun _ h => h.1);omega)
    rw [hcard] at hp
    unfold topStrong
    apply Nat.lt_of_not_ge;intro hn
    have := Nat.mul_le_mul_left q hn
    grind
  let D₀ := diffV (diffV A B) U
  have hm := cardSubtract hu
  obtain ⟨X,hx,hX⟩ := smallerSet (A:=D₀) (k:=m) (by unfold D₀;omega)
  have hi : inside X (diffV A B) := fun _ h => (hx _ h).1
  have hW : Armed G B U (emptyRows n) X :=
    ⟨fun i _ h _ hi => False.elim ((hu i hi).2 h),fun i h hi => False.elim ((hu i hi).2 h)⟩
  refine h.combine hi hX (fun _ h => (hx _ h).2) hW (V:=S) (fun _ h => False.elim h)
    (fun _ h => h) (fun _ h => False.elim h) ?_ ha
    (fun i j h h' _ hi hj => strongEnough (htop _ h hi) (htop _ h' hj) (by omega)) h₃
  intro Z hz hZ
  let V := diffV D₀ X
  have hv : inside V A := fun i h => h.1.1.1
  have h₀' : apart U V := fun i hi h => h.1.2 hi
  have hh' := cardSubtract hx
  have h₄ := holesMono G hsep hU (show inside S S from fun _ h => h)
  have h₅ := h.budget
  have h₆ : card V+2*q=matchingBudget F := by unfold V D₀ at *;omega
  have hp := plannedOddRows hsep hU hv h₀' hz h.odds h.number hZ hcard h₆
    (show q≤ℓ by omega) (by omega) (by omega) hq (by omega) hc
    (fun i hi => Nat.le_trans hr (ha i (hU _ hi))) (fun i hi => htop _ (hv _ hi) hi.1.2)
    (fun j hj i hi => hord i hi j hj.1)
    (Nat.lt_of_le_of_lt h₄ h₁) (Nat.lt_of_le_of_lt h₄ h₂)
  refine hp.change (fun _ h => h) ?_
  rintro i (hi|hi|hi)
  · exact .inl hi
  · exact .inr ⟨hu _ hi,fun h => (hx _ h).2 hi⟩
  exact .inr ⟨hi.1.1,hi.2⟩

end
end MixedForest
