import MixedForest.LineOrder

/-! # Ordinary odd paths with a protected terminal -/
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

theorem Wired.left (h : Wired G U W (P++Q)) : Wired G U W P := by
  have hi : ∀ i j, beside P i j → beside (P++Q) i j := by
    rintro i j ⟨L,R,rfl⟩
    exact ⟨L,R++Q,by simp⟩
  have hv : inside (wiredFrom P U) (wiredFrom (P++Q) U) := by
    rintro i ⟨j,hj,h⟩;exact ⟨j,hi _ _ hj,h⟩
  obtain ⟨g,hg,hp⟩ := h
  exact ⟨g,fun i j hi hj => hg i j (hv _ hi) (hv _ hj),fun i j h => hp i j (hi _ _ h)⟩

theorem bothEnds (hp : P.Nodup) (hl : 2≤P.length) :
    ∃ x y,P.head?=some x ∧ P.getLast?=some y ∧ x≠y := by
  cases P with
  | nil => contradiction
  | cons x R =>
    have hh : R≠[] := by rintro rfl;contradiction
    cases h : R.getLast? with
    | none => exact False.elim (hh (List.getLast?_eq_none_iff.mp h))
    | some y =>
      exact ⟨x,y,rfl,by rw [List.getLast?_cons_of_ne_nil hh,h],
        fun he => (List.nodup_cons.mp hp).1 (he.symm ▸ List.mem_of_getLast? h)⟩

theorem oddFree (ha : apart A S)
    (ho : ∀ i∈F,5≤i ∧ i%2=1)
    (hp : P.Nodup) (hi : inside (verts P) A) (hl : P.length=matchingBudget F)
    (hz : apart Z A) (hZ : F.length≤card Z)
    (hw : Wired G U W P) (hu : ∀ i∈P, U i → P.head?=some i) :
    Planned G A S U W (unionV Z (verts P)) (emptyRows n)
      F (matchingBudget F+F.length) (2*F.length) := by
  induction F generalizing P W Z with
  | nil => exact plannedNil
  | cons k F ih =>
    have h₀ := ho k (by simp)
    rw [matchingBudget] at hl
    rw [List.length_cons] at hZ
    obtain ⟨z,hz'⟩ := cardPos (S:=Z) (by omega)
    obtain ⟨L,R,rfl,hL⟩ := splitAtNumber (P:=P) (k:=k/2) (by omega)
    have ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp hp
    have h₄ : inside (verts L) A := fun _ he => hi _ (List.mem_append_left _ he)
    have h₅ : inside (verts R) A := fun _ he => hi _ (List.mem_append_right _ he)
    obtain ⟨x,y,hx,hy,hxy⟩ := bothEnds h₁ (by omega)
    have hh := plannedOdd ha h₁ h₄ (hz z hz') hx hy hxy hw.left
    have he : ∀ i∈R, ¬U i := by
      intro i hi hu'
      have := hu i (List.mem_append_right _ hi) hu'
      have hi' : i∈L := by
        rw [List.head?_append,hx] at this
        exact (Option.some.inj this) ▸ List.mem_of_mem_head? hx
      exact h₃ _ hi' _ hi rfl
    have hw' : Wired G U (emptyRows n) R := wireNone (fun i j hh ha =>
      ha.elim (he i hh.mem.1) (he j hh.mem.2))
    have hr := ih (Z:=without Z z) (fun i h => ho i (by simp [h])) h₂ h₅
      (by rw [List.length_append] at hl;omega) (fun _ h => hz _ h.1)
      (by have :=removeOneCard hz';omega) hw' (fun i h hu => False.elim (he i h hu))
    have hd : apart (verts (z::L)) (unionV (without Z z) (verts R)) := by
      rintro i hi (h|h) <;> rcases List.mem_cons.mp hi with rfl|hi
      · exact h.2 rfl
      · exact hz _ h.1 (h₄ _ hi)
      · exact hz _ hz' (h₅ _ h)
      exact h₃ _ hi _ h rfl
    have ht := Planned.addEmpty ha hh hr (fun _ _ h => h) hd
    rw [List.singleton_append,show 2*L.length+1=k by omega,
      show L.length+1+(matchingBudget F+F.length)=matchingBudget (k::F)+(k::F).length by
        rw [matchingBudget,List.length_cons];omega,
      show 2+2*F.length=2*(k::F).length by rw [List.length_cons];omega] at ht
    exact ht.change (fun _ h => h.elim id (fun h => False.elim h))
      (by simp only [inside,unionV,without,verts,List.mem_cons,List.mem_append];grind)

end
end MixedForest
