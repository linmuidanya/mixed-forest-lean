import MixedForest.ExchangeSites

/-! # Recovering the deleted path after a color identification -/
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

theorem edgeWithin (hp : pathOn G S P) {e : Edge n} (he : e∈pathEdges P) :
    induced G S e :=
  ⟨hp.2.2.2 e he,hp.2.2.1 _ (pathEnds he _ (.inl rfl)),hp.2.2.1 _ (pathEnds he _ (.inr rfl))⟩

namespace ExchangeSites
variable (h : ExchangeSites G A P U x y t)
include h

theorem edgeTouches {e : Edge n} (he : e ∈ pathEdges P) :
    ∃ i, A i ∧ ¬U i ∧ incident e i := by
  obtain ⟨k,a,b,ha,hb,hab⟩ := edgeIndex he
  have hs := pairVertices hab
  by_cases ht : k%2=1
  · refine ⟨b,h.track.2.2.1 _ (List.mem_of_getElem? hb),?_,?_⟩
    · rw [h.parity _ _ hb];omega
    unfold incident;grind
  refine ⟨a,h.track.2.2.1 _ (List.mem_of_getElem? ha),?_,?_⟩
  · rwa [h.parity _ _ ha]
  unfold incident;grind

theorem protectedBlock {L₀ : List Nat} (hr : rainbow c G) (hS : S=plusRoot A x)
    (hs : oneCommon (colors c (induced G S)) L₀) :
    hasPath (EvenForest.discard c G L₀) S (2*t+1) := by
  have hp := pathWiden h.track (T:=S) (by rw [hS];intro _ h;exact .inr h)
  by_cases he : ∃ e, e∈pathEdges P ∧ c e∈L₀
  · obtain ⟨e,he,hl⟩ := he
    have hm := edgeWithin hp he
    obtain ⟨i,hi,hu,hc⟩ := h.edgeTouches he
    obtain ⟨Q,hQ,hℓ⟩ := h.replaceOne hu (fun he => h.offx (he ▸ hi))
    have hQ' := pathWiden hQ (T:=S) (by rw [hS];intro _ h;exact h.1.symm)
    refine ⟨Q,⟨hQ.1,hQ.2.1,hQ'.2.2.1,?_⟩,hℓ⟩
    intro e' he'
    have hm' := edgeWithin hQ' he'
    refine ⟨hm'.1,fun hh => ?_⟩
    have heq := repInject hr hm.1 hm'.1 (hs _ _
      ((memColors _).mpr ⟨_,hm,rfl⟩) ((memColors _).mpr ⟨_,hm',rfl⟩) hl hh)
    exact (hQ.2.2.1 _ (pathEnds he' _ (heq ▸ hc))).2 rfl
  exact ⟨P,⟨hp.1,hp.2.1,hp.2.2.1,fun e he' => ⟨hp.2.2.2 e he',fun hh => he ⟨_,he',hh⟩⟩⟩,h.length⟩

theorem restore (hr : rainbow c G) (hS : S=plusRoot A x)
    (hk : antiRamsey (card (outside S)) J < countIn G (outside S)) :
    HasRainbowCopy c ((2*t+1)::J) := by
  obtain ⟨ps,hc,hi,hn,ho⟩ := coalescedCopy (L₀:=colors c (induced G S)) hr (by
    intro e _ hge he _ _ h'
    obtain ⟨e',hg,heq⟩ := (memColors _).mp h'
    have hee := repInject hr hg.1 hge heq
    subst e';exact (he.1 hg.2.1).elim) hk
  obtain ⟨Q,hQ,he⟩ := h.protectedBlock hr hS ho
  exact joinCopy hc hn hr (pathWiden hQ (fun _ hs hv => hi _ hv hs)) he

end ExchangeSites

end
end MixedForest
