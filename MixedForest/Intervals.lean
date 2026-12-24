import MixedForest.MarkEnvelope

/-! # Cyclic intervals, their boundaries and one-sided trimming -/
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

def runs (f : Fin n → Fin n) (A : VSet n) := card (diffV (forward f A) A)

def spaced (f : Fin n → Fin n) (A : VSet n) := ∀ i, A i → ¬ A (f i)

theorem forwardUnion (A : VSet n) (f : Fin n → Fin n) :
    card (unionV A (forward f A)) = card A + runs f A := by
  unfold runs
  rw [show unionV A (forward f A)=unionV A (diffV (forward f A) A) by
        funext i;apply propext;simp only [unionV,diffV];grind]
  exact sizeDisjoint (fun _ h hh => hh.2 h)

theorem Orbit.sparseIn (o : Orbit G S C f) (hz : inside Z (verts C))
    (hy : inside Y Z) (hs : spaced f Y) : 2*card Y ≤ card Z + runs f Z := by
  have h : inside (unionV Y (forward f Y)) (unionV Z (forward f Z)) := by
    rintro i (hi|⟨j,hj,rfl⟩)
    · exact .inl (hy _ hi)
    exact .inr ⟨_,hy _ hj,rfl⟩
  have ha : apart Y (forward f Y) := by
    rintro i hi ⟨j,hj,rfl⟩;exact hs _ hj hi
  have := cardMono h
  rw [sizeDisjoint ha,o.arcSize (fun _ h => hz _ (hy _ h)),forwardUnion Z f] at this
  omega

theorem Orbit.shiftOff (o : Orbit G S C f) (ha : inside A (verts C)) (B : VSet n) :
    card (diffV (forward f A) (forward f B))≤card (diffV A B) := by
  have hu : inside (diffV (forward f A) (forward f B)) (forward f (diffV A B)) := by
    rintro i ⟨⟨j,hj,rfl⟩,h⟩
    exact ⟨_,⟨hj,fun h' => h ⟨_,h',rfl⟩⟩,rfl⟩
  exact Nat.le_trans (cardMono hu) (Nat.le_of_eq (o.arcSize (fun _ h => ha _ h.1)))

theorem Orbit.breakComplement (o : Orbit G S C f) :
    runs f (diffV (verts C) Z)≤runs f Z := by
  let Y := diffV (verts C) Z
  have hi : inside Y (verts C) := diff_in _ _
  obtain ⟨P,g,o',ht,_,hg⟩ := o.back
  have h : inside (diffV Y (forward f Y)) (diffV (forward f Z) Z) := by
    intro i hh
    have he : g i∈C := ht.mem_iff.mpr (o'.step (ht.mem_iff.mp hh.1.1))
    exact ⟨⟨g i,by
      apply Classical.byContradiction;intro h
      exact hh.2 ⟨_,⟨he,h⟩,hg _ hh.1.1⟩,hg _ hh.1.1⟩,hh.1.2⟩
  unfold runs
  rw [reverseGap (o.arcSize hi)]
  exact cardMono h


theorem Orbit.trim (o : Orbit G S C f) (hz : inside Z (verts C)) (hgap : card Z<C.length)
    (hk : k≤card Z) :
    ∃ Y, inside Y Z ∧ card Y+k=card Z ∧ runs f Y≤runs f Z := by
  induction k generalizing Z with
  | zero => exact ⟨Z,fun _ h=>h,rfl,Nat.le_refl _⟩
  | succ k ih =>
    have hr : 0<runs f Z := by
      apply Nat.lt_of_not_ge;intro hr
      have hb : ∀ i,Z i→Z (f i) := by
        intro i hi
        apply Classical.byContradiction;intro hn
        have := removeOneCard (X:=diffV (forward f Z) Z) (x:=f i) ⟨⟨_,hi,rfl⟩,hn⟩
        unfold runs at hr;omega
      obtain ⟨i,hi⟩ := cardPos (show 0<card Z by omega)
      have := cardMono (o.round (hz _ hi) hi hb)
      rw [cardList o.best.1.2.1] at this;omega
    unfold runs at hr
    rw [reverseGap (o.arcSize hz)] at hr
    obtain ⟨i,hi,hprev⟩ := cardPos hr
    have hh := removeOneCard hi
    have h : inside (diffV (forward f (without Z i)) (without Z i))
        (diffV (forward f Z) Z) := by
      rintro v ⟨⟨u,hu,rfl⟩,h⟩
      exact ⟨⟨_,hu.1,rfl⟩,fun hv => h ⟨hv,fun he => hprev ⟨_,hu.1,he⟩⟩⟩
    obtain ⟨Y,hY,he,hu⟩ := ih (Z:=without Z i) (fun _ h => hz _ h.1) (by omega) (by omega)
    exact ⟨Y,fun _ h => (hY _ h).1,by omega,Nat.le_trans hu (cardMono h)⟩

theorem Orbit.contactRuns (o : Orbit G S C f) (hl : 4≤C.length)
    (hx : S x) (ho : x∉C) (hy : inside Y (verts C)) :
    2*card (into G Y x)≤card Y+runs f Y :=
  o.sparseIn hy (fun _ h => h.1) (fun _ h he =>
    o.banNext hl hx ho ⟨hy _ h.1,h.2⟩ he.2)

end
end MixedForest
