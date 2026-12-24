import MixedForest.SeedPatterns

/-! # When an exterior edge attains the spacing bound -/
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


/-- Equality at the joint spacing bound allows no mixture of shared
and private contacts. Each private contact would force a complete
period-two orbit of private contacts. -/
theorem Orbit.spacingEquality (h : Orbit G S C f) (ha : inside A (verts C)) (hu : inside U A)
    (h₁ : ∀ v, A v → ¬A (f v)) (h₂ : ∀ v, U v → ¬A (f (f v)))
    (h₃ : ∀ v, A v → ¬U (f (f v)))
    (he : 2*card A+card U=C.length) (hp : 0<card U) : inside A U := by
  let X := forward f A
  let Y := forward f (forward f U)
  have hi : inside U (verts C) := fun _ h => ha _ (hu _ h)
  have hx : inside X (verts C) := h.arcIn ha
  have hy : inside Y (verts C) := h.arcIn (h.arcIn hi)
  have hd : apart A X := by rintro _ ha ⟨i,hi,rfl⟩;exact h₁ i hi ha
  have hd' : apart (unionV A X) Y := by
    rintro _ (ha'|⟨j,hj,rfl⟩) ⟨_,⟨i,hi',rfl⟩,he⟩
    · exact h₂ i hi' (he.symm ▸ ha')
    have := h.inject (h.step (hi _ hi')) (ha _ hj) he
    exact h₁ i (hu _ hi') (this.symm ▸ hj)
  have he' : card (unionV A X)+card Y=card (verts C) := by
    rw [sizeDisjoint hd,cardList h.best.1.2.1]
    have hX : card X=card A := h.arcSize ha
    have hY : card Y=card U := (h.arcSize (h.arcIn hi)).trans (h.arcSize hi)
    omega
  have hc := peakEquality (onUnion ha hx) hy hd' he'
  let V := diffV A U
  have hnext (v) (hv : V v) : V (f (f v)) := by
    refine ⟨?_,h₃ _ hv.1⟩
    rcases hc _ (h.step (h.step (ha _ hv.1))) with (ha'|⟨j,hj,he⟩)|⟨_,⟨j,hj,rfl⟩,he⟩
    · exact ha'
    · have := h.inject (ha _ hj) (h.step (ha _ hv.1)) he
      exact (h₁ _ hv.1 (this ▸ hj)).elim
    have h₄ := h.inject (h.step (hi _ hj)) (h.step (ha _ hv.1)) he
    exact (hv.2 (h.inject (hi _ hj) (ha _ hv.1) h₄ ▸ hj)).elim
  intro i hi'
  apply Classical.byContradiction;intro hh
  have hround := h.round (A:=unionV V (forward f V)) (ha _ hi') (.inl ⟨hi',hh⟩)
    (by rintro _ (hv|⟨j,hj,rfl⟩)
        · exact .inr ⟨_,hv,rfl⟩
        exact .inl (hnext _ hj))
  obtain ⟨j,hj⟩ := cardPos hp
  rcases hround _ (hi _ hj) with h'|⟨k,hk,rfl⟩
  · exact h'.2 hj
  exact h₁ k hk.1 (hu _ hj)

theorem Orbit.rootSpacing (h : Orbit G (allV n) C f) (hl : 4≤C.length)
    (hx : x∉C) (hy : y∉C) (he : adj G x y)
    (ha : A=into G (verts C) x) (hb : B=into G (verts C) y) :
    (∀ i, unionV A B i → ¬unionV A B (f i)) ∧
    (∀ i, A i → ¬B (f (f i))) ∧ (∀ i, B i → ¬A (f (f i))) := by
  subst A B
  have hp := path2 (S:=allV n) trivial trivial he
  have hd : apart (verts [x,y]) (verts C) := by
    intro i hi;simp [verts] at hi;rcases hi with rfl|rfl <;> assumption
  have h₁ (i) (hi : into G (verts C) x i) := h.distinct hi.1 hp hd rfl rfl hi.2 hl
  have h₂ (i) (hi : into G (verts C) y i) := h.distinct hi.1 (pathReverse hp)
    (fun _ h => hd _ (List.mem_reverse.mp h)) (List.head?_reverse.trans (show [x,y].getLast?=some y by rfl))
    (List.getLast?_reverse.trans (show [x,y].head?=some x by rfl)) hi.2 hl
  refine ⟨?_,fun i hi hv => (h₁ i hi).2.1 (by simp) hv.2,
    fun i hi hv => (h₂ i hi).2.1 (by simp) hv.2⟩
  rintro v (h1|h1) (h2|h2)
  · exact h.banNext hl trivial hx h1 h2.2
  · exact (h₁ v h1).1 h2.2
  · exact (h₂ v h1).1 h2.2
  exact h.banNext hl trivial hy h1 h2.2

theorem Orbit.overlapPrice (h : Orbit G (allV n) C f) (hl : 4≤C.length)
    (hx : x∉C) (hy : y∉C) (he : adj G x y)
    (ha : A=into G (verts C) x) (hb : B=into G (verts C) y) :
    card A+card B+card (unionV A B)≤C.length ∧
      (card A+card B+card (unionV A B)=C.length →
        (card (unionV A B)=card A+card B ∨ card (unionV A B)=card A ∧ card A=card B)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.rootSpacing hl hx hy he ha hb
  let D := unionV A B
  let E : VSet n := fun i => A i ∧ B i
  have hd : inside D (verts C) := by
    rw [show D=unionV A B from rfl,ha,hb];exact fun _ hu => hu.elim And.left And.left
  have hu : inside E D := fun _ h => .inl h.1
  have hv (v) (h : E v) : ¬D (f (f v)) := fun ht => ht.elim (h₃ _ h.2) (h₂ _ h.1)
  have hw (v) (h : D v) : ¬E (f (f v)) := fun ht =>
    h.elim (fun a => h₂ _ a ht.2) (fun b => h₃ _ b ht.1)
  have ht := (h.spacing hd hu h₁ hv).1
  have hh : card D+card E=card A+card B := sizeIntersect A B
  change card A+card B+card D≤C.length ∧ (card A+card B+card D=C.length →
    card D=card A+card B ∨ card D=card A ∧ card A=card B)
  refine ⟨by omega,?_⟩
  intro h'
  by_cases hp : 0<card E
  · have hg := h.spacingEquality hd hu h₁ hv hw (by omega) hp
    have := cardMono hg
    have := cardMono (show inside A D from fun _ ha => .inl ha)
    have := cardMono (show inside B D from fun _ hb => .inr hb)
    omega
  omega

end
end MixedForest
