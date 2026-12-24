import MixedForest.PairPick

/-! # Grouping the five-vertex paths after the longer hub chains -/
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

/-- P is the list of interior hubs. Q lists the stub labels with
multiplicity. The five-vertex blocks use neither and can go last. -/
inductive Frames : List Nat → WalkList n → WalkList n → Prop where
  | nil : Frames [] [] []
  | five {F : List Nat} {P : WalkList n} : Frames F P [] → Frames (5::F) P []
  | extend {P : WalkList n} {i j : Fin n} {F : List Nat} {Q C : WalkList n} : P.head?=some i → P.getLast?=some j → Frames F Q C →
      Frames ((2*P.length+5)::F) (P++Q) (i::j::C)

theorem Frames.price (h : Frames F P Q) :
    matchingBudget F=P.length+2*F.length ∧ Q.length%2=0 ∧
    Q.length≤2*F.length ∧ Q.length≤2*P.length ∧ inside (verts Q) (verts P) := by
  induction h with
  | nil => simp [matchingBudget,inside,verts]
  | five h ih =>
    simp only [matchingBudget,List.length_cons,List.length_nil] at *
    refine ⟨by omega,trivial,by omega,by omega,?_⟩
    exact ih.2.2.2.2
  | @extend P i j F Q C hi hj h ih =>
    have hx := List.mem_of_mem_head? hi
    have hy := List.mem_of_getLast? hj
    have hp := List.length_pos_of_mem hx
    simp only [matchingBudget,List.length_cons,List.length_append] at *
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    rintro x hx'
    rcases List.mem_cons.mp hx' with rfl|hs
    · exact List.mem_append_left _ hx
    rcases List.mem_cons.mp hs with rfl|hs
    · exact List.mem_append_left _ hy
    exact List.mem_append_right _ (ih.2.2.2.2 _ hs)

theorem fiveFrames (hh : ∀ i∈F,i=5) : Frames (n:=n) F [] [] := by
  induction F with
  | nil => exact .nil
  | cons i F ih =>
    have := hh i (by simp);subst i
    exact .five (ih (by intro i hi;exact hh _ (by simp [hi])))

theorem doubleOddBudget (ho : ∀ i∈F,5≤i ∧ i%2=1) : 2*F.length≤matchingBudget F := by
  induction F with
  | nil => simp
  | cons i F ih =>
    have := ho i (by simp)
    have := ih (fun j h => ho j (by simp [h]))
    simp only [matchingBudget,List.length_cons] at *
    omega

theorem arrangeFrames (F : List Nat) (P : WalkList n)
    (ho : ∀ i∈F,5≤i ∧ i%2=1) (hl : P.length+2*F.length=matchingBudget F) :
    ∃ J Q, F.Perm J ∧ Frames J P Q := by
  by_cases hh : ∀ i∈F,i=5
  · have he := (fiveFrames (n:=n) hh).price.1
    have hP : P=[] := List.eq_nil_of_length_eq_zero (by simp at he;omega)
    subst P;exact ⟨_,_,.refl _,fiveFrames hh⟩
  have ht : ∃ i∈F,i≠5 := Classical.byContradiction (fun h =>
    hh (fun i hi => Classical.byContradiction (fun hn => h ⟨i,hi,hn⟩)))
  obtain ⟨k,hk,h₅⟩ := ht
  have hperm := List.perm_cons_erase hk
  have he := hperm.length_eq
  have hv : matchingBudget F = k/2+matchingBudget (F.erase k) := by
    rw [(perm_parameters hperm).1,matchingBudget]
  have h₀ := ho _ hk
  have h₁ := doubleOddBudget (F:=F.erase k) (fun i hi => ho i (List.mem_of_mem_erase hi))
  rw [List.length_cons] at he
  obtain ⟨L,R,rfl,hL⟩ := splitAtNumber (P:=P) (k:=k/2-2) (by omega)
  rw [List.length_append] at hl
  obtain ⟨J,Q,hJ,hQ⟩ := arrangeFrames (F.erase k) R
    (fun i hi => ho i (List.mem_of_mem_erase hi)) (by omega)
  have hp : L≠[] := fun h => by simp [h] at hL;omega
  have hfirst : ∃ i,L.head?=some i := by cases L with
    | nil => contradiction
    | cons i L => exact ⟨_,rfl⟩
  have hlast : ∃ i,L.getLast?=some i := by
    cases hh : L.reverse with
    | nil => simp at hh;contradiction
    | cons i L' =>
      have := congrArg List.reverse hh
      simp at this
      exact ⟨i,by rw [this];simp⟩
  obtain ⟨i,hi⟩ := hfirst
  obtain ⟨j,hj⟩ := hlast
  have hh := Frames.extend hi hj hQ
  rw [show 2*L.length+5=k by omega] at hh
  exact ⟨_,_,hperm.trans (hJ.cons k),hh⟩
termination_by F.length
decreasing_by
  rw [List.length_erase_of_mem hk];have := List.length_pos_of_mem hk;omega

end
end MixedForest
