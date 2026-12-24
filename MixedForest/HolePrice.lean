import MixedForest.ThirdTight

/-! # Missing incidences of a cut and its subfamilies -/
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


def holes (G : Graph n) (A B : VSet n) := card A * card B - contacts G A B

theorem contactsBound (G : Graph n) (ha : apart A B) :
    contacts G A B≤card A * card B := by
  rw [Nat.mul_comm]
  exact contactsMax ha (fun _ _ => cardMono fun _ h => h.1)

theorem holesTotal (G : Graph n) (ha : apart A B) :
    holes G A B + contacts G A B=card A*card B :=
  Nat.sub_add_cancel (contactsBound G ha)

theorem holesFlip (G : Graph n) (A B : VSet n) :
    holes G A B=holes G B A := by unfold holes;rw [contacts_comm,Nat.mul_comm]

theorem holesSplit (G : Graph n) (ha : apart A B) (hi : inside U A) :
    holes G A B=holes G U B+holes G (diffV A U) B := by
  have h₀ := holesTotal G ha
  rw [contacts_split G hi ha,←cardSubtract hi,Nat.add_mul] at h₀
  have h₁ := holesTotal G (show apart U B from fun i hu => ha i (hi i hu))
  have h₂ := holesTotal G (show apart (diffV A U) B from fun i hu => ha i hu.1)
  omega

theorem holesMono (G : Graph n) (ha : apart A B) (hi : inside U A) (hj : inside W B) :
    holes G U W≤holes G A B := by
  rw [holesSplit G ha hi,holesFlip G U B,
    holesSplit G (show apart B U from fun i hb hu => ha i (hi i hu) hb) hj,holesFlip G U W]
  omega

theorem holesStep (G : Graph n) (ha : apart A B) (hx : A x) :
    holes G A B + card (into G B x) = holes G (without A x) B + card B := by
  have h₀ := holesTotal G ha
  rw [contacts_step G ha hx,←removeOneCard hx,Nat.succ_mul] at h₀
  have h₁ := holesTotal G (show apart (without A x) B from fun i h => ha i h.1)
  omega

theorem holesBound (G : Graph n) (ha : apart A B) (hx : A x) :
    card B ≤ holes G A B + card (into G B x) := by
  rw [holesStep G ha hx];omega

theorem holesFloor (G : Graph n) (ha : apart A B) (hi : inside U A)
    (hd : ∀ x, U x → card (into G B x)+k≤card B) :
    k*card U≤holes G A B := by
  apply Nat.le_trans _ (holesMono G ha hi (fun _ h => h))
  have h₀ : apart U B := fun i hu => ha i (hi i hu)
  have hh := holesTotal G h₀
  have h₁ := contactsMax (G:=G) h₀ (k:=card B-k) (by intro i hu;have := hd i hu;omega)
  by_cases hk : k≤card B
  · have := congrArg (· *card U) (Nat.sub_add_cancel hk)
    grind
  by_cases hp : 0<card U
  · obtain ⟨i,hi'⟩ := cardPos hp
    have := hd i hi'
    omega
  rw [show card U=0 by omega,Nat.mul_zero];omega

theorem rowsBound (G : Graph n) (ha : apart A B) (h : holes G A B≤k) :
    ∃ U, inside U B ∧ fullCut G A U ∧ card B≤card U+k := by
  let U := fun y => B y ∧ ∀ x,A x → adj G x y
  have hi : inside U B := fun _ h => h.1
  refine ⟨U,hi,fun _ _ hx hy => hy.2 _ hx,?_⟩
  have hd := holesFloor G (fun i hb ha' => ha i ha' hb)
    (show inside (diffV B U) B from fun _ h => h.1) (k:=1) (by
      intro y hy
      apply Nat.lt_of_not_ge
      intro hd
      exact hy.2 ⟨hy.1,fun _ hx => adjSym (intoFull hd hx)⟩)
  rw [holesFlip G B A,Nat.one_mul] at hd
  have := cardSubtract hi;omega

theorem incomingSize (hf : ∀ i j, A i → A j → f i=f j → i=j) :
    card (forward f A)=card A := by
  have e : forward f A=verts ((vertices A).map f) := by
    funext x;apply propext;simp [forward,verts,vertexMem]
  have hh := mappedDistinct (f:=f) (distinctVertices A)
    (fun _ hx _ hy => hf _ _ (vertexMem.mp hx) (vertexMem.mp hy))
  rw [e,cardList hh,List.length_map];rfl

end
end MixedForest
