import MixedForest.PickMarks

/-! # Building a genuine prefix from consecutive deep vertices -/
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

theorem Orbit.firstStart (hf : Orbit G S C f) (hs : inside Z (verts C)) (hz : Z z)
    (hc : card Z<C.length) : ∃i,i∈C ∧ ¬Z i ∧ Z (f i) := by
  apply Classical.byContradiction;intro hn
  have ha : inside Z (forward f Z) := by
    obtain ⟨P,g,og,hm,_,hb⟩ := hf.back
    intro j hj
    have h' := hs j hj
    have hg' : g j∈C := hm.mem_iff.mpr (og.step (hm.mem_iff.mp h'))
    refine ⟨_,?_,hb j h'⟩
    exact Classical.byContradiction (fun h => hn ⟨_,hg',h,by rwa [hb j h']⟩)
  have ht := insideEq ha (sendCard _ _)
  have hu := hf.round (hs _ hz) hz (by intro i hi;rw [ht];exact ⟨_,hi,rfl⟩)
  have := cardMono hu
  rw [cardList hf.best.1.2.1] at this;omega

theorem gapDeep : inside (depths C A I B) (gapRows C A I B) :=
  fun _ h => ⟨h.1,fun he => h.2 (he.elim Or.inl (fun hh => .inr (.inl hh.1)))⟩

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem nextDeep (hi : depths C A I B i) :
    gapRows C A I B (f i) ∧ ¬I (f i) := by
  have hA : ¬A i := fun ha => hi.2 (.inl ha)
  have hB : ¬B i := fun hb => hi.2 (.inr (.inr hb))
  have ht := sp.notAhead hi.1 hA
  exact ⟨⟨sp.turn.step hi.1,fun h => h.elim (sp.notNext hi.1 hB) (fun hh => ht hh.1)⟩,ht⟩

theorem beforeDeep (hv : i∈C) (hi : depths C A I B (f i)) :
    diffV I B i ∨ depths C A I B i := by
  have hA : ¬A i := fun ha => hi.2 (.inr (.inl (by rw [sp.ahead];exact ⟨_,ha,rfl⟩)))
  have hB : ¬B i := fun hb => hi.2 (.inl (by rw [←sp.behind];exact ⟨_,hb,rfl⟩))
  by_cases he : I i
  · exact .inl ⟨he,hB⟩
  exact .inr ⟨hv,fun h => h.elim hA (fun hr => hr.elim he hB)⟩

theorem longRun (hp : 1≤p) (hn : ¬spaced f (depths C A I B)) :
    Starts G A (gapRows C A I B) (allV n) 1 := by
  let D := depths C A I B
  let Z : VSet n := fun i => D i ∧ D (f i)
  have hz : ∃z,Z z := Classical.byContradiction (fun ht => hn (fun z hi hj => ht ⟨z,hi,hj⟩))
  obtain ⟨z,hz⟩ := hz
  have hZ : inside Z D := fun _ h => h.1
  have h₀ : card Z<C.length := by
    have := cardMono hZ
    have := sp.counts;unfold D at *;omega
  obtain ⟨i,hi,hh,hj,hk⟩ := sp.turn.firstStart (fun _ h => (hZ _ h).1) hz h₀
  have hI := (sp.beforeDeep hi hj).resolve_right (fun he => hh ⟨he,hj⟩)
  obtain ⟨ha,_,_,t,ht,_,he⟩ := sp.gapStart hI
  have hm := sp.nextDeep hk
  have h₂ : f (f (f i))≠f i :=
    (sp.turn.noCoincide hj.1 (a:=0) (d:=2) (by omega) (by have := sp.wide;omega)).symm
  exact .four (path4 hm.1 (gapDeep _ hk) (gapDeep _ hj) ha
    (adjSym (sp.turn.beside hk.1)) (adjSym (sp.turn.beside hj.1)) (adjSym (sp.turn.beside hi))
    h₂ (fun h => hm.2 (h.symm ▸ hI.1)) (fun h => hk.2 (.inr (.inl (h.symm ▸ hI.1)))))
    rfl rfl he ht trivial
end Spine


theorem Starts.transfer (hs : Starts G A Y V η) (hl : subgraph G H) : Starts H A Y V η := by
  cases hs with
  | four hp h₄ hy ha hi hv => exact .four (pathLift hp hl) h₄ hy (carryAdj hl ha) hi hv
  | two hx hy hu hv he he' h₁ h₂ h₃ h₄ ha ha' hi hj hw hw' hn =>
    exact .two hx hy hu hv (carryAdj hl he) (carryAdj hl he') h₁ h₂ h₃ h₄
      (carryAdj hl ha) (carryAdj hl ha') hi hj hw hw' hn

theorem poolCard (hh : Roomy G A V m k) (hm : 3≤m) : m≤card V := by
  apply Nat.ge_of_not_lt;intro ht
  obtain ⟨y,hy,hy',_⟩ := hh m hm (Nat.le_refl _) V ht
  exact hy' hy

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem singleNeighbor (hp : 2≤p) (hw : w=1) (hi : A i) :
    ∃j,middleRows I B j ∧ adj G i j := by
  apply Classical.byContradiction;intro hn
  have hs : diffV I B (f i) := by
    have hv : I (f i) := by rw [sp.ahead];exact ⟨_,hi,rfl⟩
    exact ⟨hv,fun h => hn ⟨_,⟨hv,h⟩,sp.turn.beside (sp.cost.inA _ hi)⟩⟩
  let Z := unionV (without A i) (middleRows I B)
  have ht (v : Fin n) (hv : Z v) : Z (f v) := by
    rcases hv with hv|hv
    · have hI : I (f v) := by rw [sp.ahead];exact ⟨_,hv.1,rfl⟩
      refine .inr ⟨hI,?_⟩
      apply Classical.byContradiction;intro hh
      have := unitSame (show card (diffV I B)≤1 by simp [sp.breaks,hw]) ⟨hI,hh⟩ hs
      exact hv.2 (sp.turn.inject (sp.cost.inA _ hv.1) (sp.cost.inA _ hi) this)
    refine .inl ⟨by rw [←sp.behind];exact ⟨_,hv.2,rfl⟩,?_⟩
    intro e;exact hn ⟨v,hv,e ▸ adjSym (sp.turn.beside (sp.cost.inI _ hv.1))⟩
  obtain ⟨z,hz⟩ := cardPos (show 0<card (without A i) by
    have := cardMinAfter A i;have := sp.cost.marks;omega)
  have he := sp.turn.round (sp.cost.inA _ hz.1) (show Z z from .inl hz) ht _ (sp.cost.inA _ hi)
  exact he.elim (fun hh => hh.2 rfl) (fun hh => sp.cost.leftGap _ hi hh.1)
end Spine
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem singleLaunch (hr : rep c H) (hs : Starts H A (gapRows C A I B) (allV n) 1)
    (hf : ∀i,A i → 2≤card (into H (regularPool C I B) i))
    (ht : TwoPartners H A (regularPool C I B))
    (hh : Roomy H A (regularPool C I B) (b+q) (2*q)) : False := by
  have hp := h.trace.cost.marks
  cases hs with
  | four hv h₄ hy he hi _ =>
    refine h.toNoPairCase.byOnePrefix h.multiple hr hv (.inr h₄) hy hi he (by omega)
      (fun _ hit h' => h.trace.poolAway _ h' hit)
      (fun i hit h' => h'.elim (gapOff _ hit) (gapSep i hit))
      ?_ hf ht (by rwa [hp])
    rw [hp];exact poolCard hh (by have := h.limits;omega)

theorem representativeFour (hs : Starts G A (gapRows C A I B) (allV n) 1)
    (hf : ∀i,A i → 2≤card (into G (regularPool C I B) i)) : False := by
  have hv : regularPool C I B x := .inl h.trace.out
  have hl := h.lift.lift
  exact h.singleLaunch h.lift.full (hs.transfer hl)
    (fun i hi => Nat.le_trans (hf i hi) (fewerInto _ _ hl))
    (allPartner (by rw [h.trace.cost.marks];have := h.limits;omega) hv
      (fun _ hi => carryAdj hl (h.trace.toWitness hi)))
    (moreRoom hl (fun _ h => h) (h.roomy (wholeTrim G) (Nat.zero_le _)))

theorem moreGaps : 2≤w := by
  have := h.limits
  apply Nat.ge_of_not_lt;intro hv
  have hs : ¬spaced f (depths C A I B) := by
    intro hs
    have := h.trace.counts
    have := h.orbit.sparseIn (Z:=depths C A I B) (Y:=depths C A I B) (diff_in (verts C) _)
      (fun _ h => h) hs
    have := h.trace.residual;omega
  apply h.representativeFour (h.trace.longRun (by omega) hs)
  intro i hi
  obtain ⟨j,hj,he⟩ := h.trace.singleNeighbor (by omega) (by omega) hi
  apply Nat.ge_of_not_lt;intro hd
  have heq := unitSame (show card (into G (regularPool C I B) i)≤1 by omega)
    ⟨.inl h.trace.out,h.trace.toWitness hi⟩ ⟨.inr hj,he⟩
  exact h.trace.out (heq.symm ▸ h.trace.cost.inI _ hj.1)
end Roof

end
end MixedForest
