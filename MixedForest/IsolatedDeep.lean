import MixedForest.RaisedSeeds

/-! # Four-vertex starts from the retained interior edges -/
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

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem priorDeep (hi : depths C A I B i) (hs : spaced f (depths C A I B)) :
    ∃j,diffV I B j ∧ f j=i := by
  obtain ⟨Q,g,og,hm,_,hb⟩ := sp.turn.back
  have hv : g i∈C := hm.mem_iff.mpr (og.step (hm.mem_iff.mp hi.1))
  have ht : depths C A I B (f (g i)) := by rw [hb i hi.1];exact hi
  exact ⟨_,(sp.beforeDeep hv ht).resolve_right (fun h => hs _ h ht),hb _ hi.1⟩

theorem tailDeep (hi : depths C A I B i) (hs : spaced f (depths C A I B)) :
    diffV B I (f i) := by
  obtain ⟨hgap,ho⟩ := sp.nextDeep hi
  refine ⟨?_,ho⟩
  apply Classical.byContradiction;intro hn
  exact hs _ hi ⟨hgap.1,fun h => h.elim (gapOff _ hgap) (fun hr => hr.elim ho hn)⟩

theorem beforeTail (hi : diffV B I i) :
    ∃t,gapRows C A I B t ∧ f t=i ∧ adj G t i := by
  obtain ⟨Q,g,og,hm,_,hb⟩ := sp.turn.back
  have hv := sp.cost.inJ i hi.1
  have ht : g i∈C := hm.mem_iff.mpr (og.step (hm.mem_iff.mp hv))
  have hf := hb i hv
  refine ⟨_,⟨ht,?_⟩,hf,by simpa only [hf] using sp.turn.beside ht⟩
  rintro (ha|h)
  · exact hi.2 (by rw [sp.ahead];exact ⟨_,ha,hf⟩)
  exact sp.cost.rightGap i (by rw [←sp.behind];exact ⟨_,h.2,hf⟩) hi.1

theorem tailCount : card (diffV B I)=w := by
  rw [reverseGap (sp.cost.right.trans sp.cost.left.symm),sp.breaks]

theorem isolatedJoin (hs : spaced f (depths C A I B)) (hz : depths C A I B z)
    (hj : diffV B I j) (hh : j≠f z) (he : adj G j z) :
    Starts G A (gapRows C A I B) (allV n) 1 := by
  obtain ⟨l,hl,hf⟩ := sp.priorDeep hz hs
  obtain ⟨hv,_,_,a,ha,_,had⟩ := sp.gapStart hl
  obtain ⟨t,ht,hte,hadj⟩ := sp.beforeTail hj
  have h₁ : t≠z := fun e => hh (hte.symm.trans (congrArg f e))
  have h₂ : t≠l := fun e => adjNe he (hte.symm.trans ((congrArg f e).trans hf))
  have h₃ : j≠l := fun e => hj.2 (e.symm ▸ hl.1)
  have h₄ : gapRows C A I B j :=
    ⟨sp.cost.inJ _ hj.1,fun h => h.elim (fun ha => sp.cost.rightGap _ ha hj.1) (fun hh => hj.2 hh.1)⟩
  have h₅ := sp.turn.beside hv.1;rw [hf] at h₅
  exact .four (path4 ht h₄ (gapDeep _ hz) hv hadj he (adjSym h₅) h₁ h₂ h₃) rfl rfl had ha trivial
end Spine

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem vertexReserve (i) (hi : A i) :
    2≤card (into G (regularPool C I B) i) := by
  exact Nat.le_trans (h.repeatable _ hi) (intoMono G i
    (fun _ hv => .inl (h.separation _ hv.1)))

theorem soleCase : η=1 := by
  have h₀ := h.params
  have hp := h.trace.cost.marks
  have := h.limits
  apply Classical.byContradiction;intro he
  have he' : η=0 := by omega
  have hl := h.lift.lift
  have hs : Starts R A (gapRows C A I B) (allV n) η := by
    rw [he'];exact (h.trace.twin h.twice).transfer hl
  refine h.toNoPairCase.startsActual h.multiple h.evens h.lift.full hp gapOff hs
    (fun _ h' => h.trace.poolAway _ h') gapSep
    (fun i hi => Nat.le_trans (h.vertexReserve i hi) (fewerInto _ _ hl))
    (manyMates (by omega) (Or.inl h.trace.out)
      (fun _ hi => carryAdj hl (h.trace.toWitness hi))) ?_
  rw [hp];exact moreRoom hl (fun _ h => h) (h.roomy (wholeTrim G) (Nat.zero_le _))

theorem noArc : ¬Starts G A (gapRows C A I B) (allV n) 1 :=
  fun hs => h.representativeFour hs h.vertexReserve

theorem isolated : spaced f (depths C A I B) := by
  apply Classical.byContradiction;intro hn
  exact h.noArc (h.trace.longRun (by have := h.limits;omega) hn)

theorem paidDeep (hz : depths C A I B z) : 0<unusedPrice G C b w := by
  have hw := h.twice
  have h₀ := h.limits
  obtain ⟨j,hj,hn⟩ := cardPos (show 0<card (without (diffV B I) (f z)) by
    have := cardMinAfter (diffV B I) (f z);have := h.trace.tailCount;omega)
  have hc : card (verts C)=2*b+(C.length-2*b) := by rw [cardList h.best.1.2.1];omega
  have hd := h.trace.cost.retainedBill h.trace.breaks hc (by omega)
  have ha : apart (diffV B I) (diffV (verts C) (unionV I B)) :=
    fun _ hv ht => ht.2 (.inr hv.1)
  have he := holesBound G ha hj
  apply Nat.pos_of_ne_zero;intro ht
  unfold unusedPrice at ht
  exact h.noArc (h.trace.isolatedJoin h.isolated hz hj hn
    (intoFull (B:=diffV (verts C) (unionV I B)) (by omega) ⟨hz.1,fun h' => hz.2 (.inr h')⟩))

theorem donors : 4≤card (wholeRows G C W b) := by
  apply h.wholeFour h.twice h.soleCase
  by_cases he : C.length=2*b+w
  · exact .inl he
  obtain ⟨z,hz⟩ := cardPos (show 0<card (depths C A I B) by
    have := h.trace.counts;omega)
  exact .inr (h.paidDeep hz)
end ChoiceRoof

end
end MixedForest
