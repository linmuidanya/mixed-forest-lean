import MixedForest.RoofPrice

/-! # Full rows on a fixed maximum cycle -/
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

def marksOf (G : Graph n) (C : WalkList n) (X : VSet n) : VSet n :=
  fun i => ∃y,X y ∧ into G (verts C) y i

theorem cardOffEq (ha : card A=card Y) :
    card (diffV A Y)=card (diffV Y A) := by
  have h₀ := within_split A Y;have := within_split Y A
  have hc : within A Y=within Y A := funext fun _ => propext And.comm
  rw [hc] at h₀;omega

theorem offWitness (ha : card A=card Y) (hi : diffV A Y i) :
    ∃z,diffV Y A z := by
  have := hallCardPos hi;have := cardOffEq ha;exact cardPos (by omega)
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem priceLimit :
    1+(C.length-2*b+w)/2<b ∨ (b=4 ∧ w=3 ∧ C.length=11) := by
  have := h.prices.1
  unfold roofBase at this;dsimp only at this;exact this.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem markCover : inside A (marksOf G C (wholeRows G C W b)) := by
  intro i hi
  exact ⟨x,h.own,h.trace.cost.inA _ hi,adjSym (h.trace.toWitness hi)⟩

theorem avoidsRim (hy : wholeRows G C W b y) (hp : 1+(C.length-2*b+w)/2<b)
    (hi : into G (verts C) y i) : ¬unionV I B i := by
  intro hr
  have h₁ := hallCardPos (show into G (unionV I B) y i from ⟨hr,hi.2⟩)
  have := (h.fullClear hy hp).1;omega

theorem oneChange (hy : wholeRows G C W b y) :
    card (diffV A (into G (verts C) y)) ≤ 1 := by
  have hw := h.separation _ hy.1
  have ht : card A=card (into G (verts C) y) := h.trace.cost.marks.trans hy.2.symm
  rcases h.priceLimit with hp|⟨hp,hw',hl⟩
  · refine Nat.le_trans (cardMono ?_) (h.fullClear hy hp).2
    exact fun _ hi => ⟨hi.1,fun h' => hi.2 ⟨h.trace.cost.inA _ hi.1,h'.2⟩⟩
  rw [cardOffEq ht]
  refine Nat.le_trans (cardMono ?_) (h.trace.lastRim h.peak hw (by omega))
  rintro i ⟨⟨hi,he⟩,hn⟩
  refine ⟨?_,he⟩
  apply Classical.byContradiction;intro hr
  have := hallCardPos (show depths C A I B i from ⟨hi,fun h => h.elim hn hr⟩)
  have := h.trace.counts;omega

theorem changeBetween (hy : wholeRows G C W b y) (hz : wholeRows G C W b z) :
    card (diffV (into G (verts C) y) (into G (verts C) z))≤1 := by
  obtain ⟨_,_,_,_,_,h'⟩ := h.fromRow hy
  exact h'.oneChange hz

theorem missingEqual (hy : wholeRows G C W b y) (hz : wholeRows G C W b z)
    (hi : diffV (into G (verts C) y) A i) (hj : diffV (into G (verts C) z) A j)
    (hne : i≠j) :
    ∃a,diffV A (into G (verts C) y) a ∧ diffV A (into G (verts C) z) a := by
  have hv := h.trace.cost.marks
  obtain ⟨a,ha⟩ := offWitness (hy.2.trans hv.symm) hi
  refine ⟨a,ha,ha.1,?_⟩
  intro hz'
  have ht' : ¬into G (verts C) y j := fun h' => hne
    (unitSame (by rw [cardOffEq (hy.2.trans hv.symm)];exact h.oneChange hy)
      hi (show diffV (into G (verts C) y) A j from ⟨h',hj.2⟩))
  exact hj.2 ((unitSame (h.changeBetween hz hy) ⟨hz',ha.2⟩ ⟨hj.1,ht'⟩) ▸ ha.1)
end Roof


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem jumpMissing (hy : y∉C) (hi : into G (verts C) y i)
    (hh : I i) (hj : middleRows I B j) :
    diffV A (into G (verts C) y) (f j) := by
  have ht := (sp.turn.flankHit sp.anchor sp.ahead sp.out hy sp.wide rfl hi hh).2
  exact ⟨by rw [←sp.behind];exact ⟨_,hj.2,rfl⟩,fun h => ht _ h ⟨_,hj.1,rfl⟩⟩
end Spine
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem flankEquations (hy : wholeRows G C W b y) (hi : into G (verts C) y i)
    (ha : diffV A (into G (verts C) y) u) :
    (I i → f u=i) ∧ (B i → f i=u) := by
  have hv := h.separation _ hy.1
  constructor
  · intro hh
    rw [h.trace.ahead] at hh
    obtain ⟨a,ha',rfl⟩ := hh
    have hm : diffV A (into G (verts C) y) a :=
      ⟨ha',fun h' => h.orbit.banNext h.trace.wide trivial hv h' hi.2⟩
    rw [unitSame (h.oneChange hy) ha hm]
  intro hh
  exact unitSame (h.oneChange hy)
    ⟨by rw [←h.trace.behind];exact ⟨_,hh,rfl⟩,fun h' =>
      h.orbit.banNext h.trace.wide trivial hv hi h'.2⟩ ha

theorem shiftUnique (hy : wholeRows G C W b y) (hz : wholeRows G C W b z)
    (hi : into G (verts C) y i) (hj : into G (verts C) z j)
    (ha : diffV A (into G (verts C) y) u) (ha' : diffV A (into G (verts C) z) u)
    (hh : I i) (hh' : unionV I B j) (hm : 0<card (middleRows I B)) : i=j := by
  have h₁ := h.flankEquations hy hi ha
  have h₂ := h.flankEquations hz hj ha'
  have hj' : I j := by
    rcases hh' with hj'|hj'
    · exact hj'
    obtain ⟨t,ht⟩ := cardPos hm
    have he := unitSame (h.oneChange hy)
      (h.trace.jumpMissing (h.separation _ hy.1) hi hh ht) ha
    have h₃ := h.orbit.inject (h.trace.cost.inI _ ht.1) hj.1 (he.trans (h₂.2 hj').symm)
    exact h₃ ▸ ht.1
  exact (h₁.1 hh).symm.trans (h₂.1 hj')

theorem extraUnique (hw : 2≤w) (hy : wholeRows G C W b y) (hz : wholeRows G C W b z)
    (hi : diffV (into G (verts C) y) A i) (hj : diffV (into G (verts C) z) A j) :
    i=j := by
  apply Classical.byContradiction;intro hn
  rcases h.priceLimit with hp|⟨hb,hw',hc⟩
  · have h₁ : depths C A I B i := ⟨hi.1.1,fun he =>
      he.elim hi.2 (h.avoidsRim hy hp hi.1)⟩
    have h₂ : depths C A I B j := ⟨hj.1.1,fun he =>
      he.elim hj.2 (h.avoidsRim hz hp hj.1)⟩
    have := h.limits;have := h.trace.counts
    have h₃ : C.length=2*b+4 := by
      have : 2≤card (depths C A I B) := by
        apply Nat.ge_of_not_lt;intro hm
        exact hn (unitSame (by omega) h₁ h₂)
      omega
    let Z : VSet n := fun a => ∃v,wholeRows G C W b v ∧ diffV (into G (verts C) v) A a
    have he : inside Z (depths C A I B) := by
      rintro a ⟨v,hv,hv'⟩
      exact ⟨hv'.1.1,fun ht => ht.elim hv'.2 (h.avoidsRim hv hp hv'.1)⟩
    have hs : spaced f Z := by
      rintro a ⟨v,hv,hv'⟩ ⟨z,hz,hz'⟩
      obtain ⟨I',B',w',L',r',h'⟩ := h.fromRow hv
      have hp' := h'.priceLimit.resolve_right (by omega)
      apply h'.avoidsRim hz hp' hz'.1
      exact .inl (by rw [h'.trace.ahead];exact ⟨_,hv'.1,rfl⟩)
    have ht := h.oneExtra he hs (by
      rintro a ⟨v,hv,hv'⟩;exact ⟨v,h.separation _ hv.1,hv'.1.2⟩)
    exact hn (unitSame ht ⟨_,hy,hi⟩ ⟨_,hz,hj⟩)
  have := h.trace.counts;have := h.trace.sharedCount
  have hm : 0<card (middleRows I B) := by omega
  have he : ∀a,verts C a → ¬A a → unionV I B a := by
    intro a hv ha
    apply Classical.byContradiction;intro ht
    have := hallCardPos (show depths C A I B a from ⟨hv,fun h => h.elim ha ht⟩);omega
  obtain ⟨a,ha,ha'⟩ := h.missingEqual hy hz hi hj hn
  have h₁ := he i hi.1.1 hi.2
  have h₂ := he j hj.1.1 hj.2
  by_cases hI : I i
  · exact hn (h.shiftUnique hy hz hi.1 hj.1 ha ha' hI h₂ hm)
  by_cases hj' : I j
  · exact hn (h.shiftUnique hz hy hj.1 hi.1 ha' ha hj' h₁ hm).symm
  have fi := (h.flankEquations hy hi.1 ha).2 (h₁.resolve_left hI)
  have fj := (h.flankEquations hz hj.1 ha').2 (h₂.resolve_left hj')
  exact hn (h.orbit.inject hi.1.1 hj.1.1 (fi.trans fj.symm))
end Roof

end
end MixedForest
