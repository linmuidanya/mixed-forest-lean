import MixedForest.EdgeSpacing

/-! # A full contact row with an adjacent exterior witness -/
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


theorem Orbit.pairedMaximum (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : y∉C) (he : adj G x y)
    (ha : A=into G (verts C) x) (hb : B=into G (verts C) y)
    (hp : 2≤card A) (hc : C.length=2*card A+2) :
    inside B A ∧ (2≤card B → card A=2) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.rootSpacing (by omega) hx hy he ha hb
  obtain ⟨h₃,h₄⟩ := h.overlapPrice (by omega) hx hy he ha hb
  have hu : inside A (unionV A B) := fun _ h => .inl h
  have hv : inside B (unionV A B) := fun _ h => .inr h
  have h₅ := cardMono hu
  have h₆ := cardMono hv
  have ha' : inside A (verts C) := by rw [ha];exact fun _ h => h.1
  have hb' : inside B (verts C) := by rw [hb];exact fun _ h => h.1
  constructor
  · intro i hi
    apply Classical.byContradiction;intro h'
    have hv' := cardStrict hu (hv _ hi) h'
    have hn := removeOneCard hi
    have hh := h.opposite (onUnion ha' hb') h₀ (by omega) _ (hv _ hi)
    have hi' := hh.resolve_left (h₂ _ hi)
    have hh' := h.noReturn (hb' _ hi) (k:=2) (by decide) (by omega)
    have := removeOneCard (show without B i (f (f i)) from ⟨hi',hh'⟩)
    omega
  intro hh
  specialize h₄ (by omega)
  omega

theorem Orbit.dividedThree (h : Orbit G (allV n) C f)
    (hi : inside A (verts C)) (hs : ∀ i, A i → ¬A (f i))
    (ht : ∀ i, A i → ¬A (f (f i))) (he : C.length=3*card A) :
    (∀ i∈C, ∃ j, A j ∧ (i=j ∨ i=f j ∨ i=f (f j))) ∧
    (∀ i, A i → A (f (f (f i)))) := by
  let U := forward f A
  let V := forward f U
  have hu : inside U (verts C) := h.arcIn hi
  have hv : inside V (verts C) := h.arcIn hu
  have hd : apart A U := by rintro _ hv ⟨i,hi,rfl⟩;exact hs _ hi hv
  have hw : apart (unionV A U) V := by
    rintro _ (ha|ha) hv
    · rcases hv with ⟨_,⟨i,hi,rfl⟩,rfl⟩;exact ht _ hi ha
    exact h.apartShift hi hu hd _ ha hv
  have hc := peakEquality (onUnion hi hu) hv hw (by
    rw [sizeDisjoint hd,cardList h.best.1.2.1]
    have h₀ : card U=card A := h.arcSize hi
    have h₁ : card V=card U := h.arcSize hu
    omega)
  constructor
  · intro i h'
    rcases hc _ h' with (ha|⟨j,hj,rfl⟩)|⟨_,⟨j,hj,rfl⟩,rfl⟩
    · exact ⟨_,ha,.inl rfl⟩
    · exact ⟨_,hj,.inr (.inl rfl)⟩
    exact ⟨_,hj,.inr (.inr rfl)⟩
  intro i hi'
  have hi₁ := h.step (hi _ hi')
  have hi₂ := h.step hi₁
  rcases hc _ (h.step hi₂) with (ha|⟨j,hj,he⟩)|⟨_,⟨j,hj,rfl⟩,he⟩
  · exact ha
  · exact (ht _ hi' (h.inject (hi _ hj) hi₂ he ▸ hj)).elim
  have hh := h.inject (h.step (hi _ hj)) hi₂ he
  exact (hs _ hi' (h.inject (hi _ hj) hi₁ hh ▸ hj)).elim

theorem Orbit.pairedSix (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : active G (verts C) y) (he : adj G x y)
    (ha : A=into G (verts C) x) (hp : card A=2) (hc : C.length=6) :
    (∀ i∈C, ∃ j, A j ∧ (i=j ∨ i=f j ∨ i=f (f j))) ∧
    (∀ i, A i → A (f (f (f i)))) := by
  have hi : inside A (verts C) := by rw [ha];exact fun _ h => h.1
  obtain ⟨_,h₁,h₂⟩ := h.rootSpacing (by omega) hx hy.1 he ha rfl
  have hu := (h.pairedMaximum hx hy.1 he ha rfl (by omega) (by omega)).1
  have hs : ∀ i, A i → ¬A (f i) := by
    rw [ha];exact fun _ hi hi' => h.banNext (by omega) trivial hx hi hi'.2
  refine h.dividedThree hi hs ?_ (by omega)
  intro i hi' hf
  obtain ⟨a,h₃,h₄⟩ := hy.2
  have ha' : into G (verts C) y a := ⟨h₃,h₄⟩
  have hne : i≠f (f i) := Ne.symm (h.noReturn (hi _ hi') (k:=2) (by decide) (by omega))
  have hh : inside (verts [i,f (f i)]) A := by
    intro z hz;simp [verts] at hz;rcases hz with rfl|rfl <;> assumption
  have hin : a∈[i,f (f i)] := by
    apply Classical.byContradiction;intro h'
    have := cardStrict hh (hu _ ha') h'
    rw [cardList (by simp [hne])] at this
    simp at this;omega
  simp at hin
  rcases hin with rfl|rfl
  · exact h₂ _ ha' hf
  exact h₁ _ hi' ha'

end
end MixedForest
