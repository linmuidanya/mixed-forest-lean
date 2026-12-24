import MixedForest.IsolatedDeep

/-! # A replacement at a junction creates a new regular middle -/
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

theorem nextAnchor (hj : B j) : A (f j) := by rw [←sp.behind];exact ⟨_,hj,rfl⟩

theorem hitsRim (hy : y∉C) (hi : into G (verts C) y i)
    (hh : I i) (hj : middleRows I B j)
    (hchange : card (diffV A (into G (verts C) y))≤1)
    (hu : diffV A (into G (verts C) y) u) :
    adj G u j := by
  have he := unitSame hchange (sp.jumpMissing hy hi hh hj) hu
  exact he ▸ adjSym (sp.turn.beside (sp.cost.inI _ hj.1))

theorem keepMid {A' I' B' : VSet n} {w' : Nat}
    (sp' : Spine G C y f A' I' B' p w') (hj : middleRows I B j)
    (h₀ : ∀a,A a → adj G a j → A' a) : middleRows I' B' j := by
  have hi := hj.1;rw [sp.ahead] at hi
  obtain ⟨a,ha,hf⟩ := hi
  have he := sp.turn.beside (sp.cost.inA _ ha);rw [hf] at he
  refine ⟨by rw [sp'.ahead];exact ⟨_,h₀ a ha he,hf⟩,?_⟩
  exact Classical.byContradiction (fun hh => sp'.notNext (sp.cost.inI _ hj.1) hh
    (h₀ _ (sp.nextAnchor hj.2) (adjSym (sp.turn.beside (sp.cost.inI _ hj.1)))))

theorem newMid {A' I' B' : VSet n} {w' : Nat}
    (sp' : Spine G C y f A' I' B' p w') (hl : 4<C.length)
    (hchange : card (diffV A A')≤1)
    (hs : spaced f (depths C A I B)) (hz : depths C A I B z) (he : A' z) :
    ∃v,middleRows I' B' v ∧ ¬middleRows I B v := by
  obtain ⟨t,ht,ht'⟩ := sp.priorDeep hz hs
  obtain ⟨hv,_,_,a,ha,heq,_⟩ := sp.gapStart ht
  have hr := sp.tailDeep hz hs
  have h₁ := sp.nextAnchor hr.1
  have h₂ := sp.cost.inA _ ha
  by_cases ha' : A' a
  · refine ⟨t,⟨by rw [sp'.ahead];exact ⟨_,ha',heq⟩,?_⟩,fun h => ht.2 h.2⟩
    exact Classical.byContradiction (fun hn => sp'.notNext hv.1 hn (by rwa [ht']))
  have hk : A' (f (f z)) := by
    apply Classical.byContradiction;intro hn
    have hne : a≠f (f (f (f a))) := sp.turn.noCoincide h₂ (a:=0) (d:=4) (by omega) hl
    rw [heq,ht'] at hne
    exact hne (unitSame hchange ⟨ha,ha'⟩ ⟨h₁,hn⟩)
  refine ⟨f z,⟨by rw [sp'.ahead];exact ⟨_,he,rfl⟩,?_⟩,fun h => hr.2 h.1⟩
  exact Classical.byContradiction (fun hn => sp'.notNext (sp.turn.step hz.1) hn hk)
end Spine

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem deepChange (hy : wholeRows G C W b y)
    (hu : diffV A (into G (verts C) y) u)
    (hm : ∀ j,middleRows I B j → ¬adj G u j)
    (hi : diffV (into G (verts C) y) A i) : depths C A I B i := by
  refine ⟨hi.1.1,fun he => he.elim hi.2 ?_⟩
  intro ht
  rcases h.priceLimit with hp|⟨hb,hw,_⟩
  · exact h.avoidsRim hy hp hi.1 ht
  obtain ⟨j,hj⟩ := cardPos (show 0<card (middleRows I B) by
    have := h.trace.sharedCount;omega)
  have hv := h.separation _ hy.1
  have hchg := h.oneChange hy
  apply hm j hj
  rcases ht with hh|hh
  · exact h.trace.hitsRim hv hi.1 hh hj hchg hu
  obtain ⟨P,g,hp,sp⟩ := h.trace.flipped h.peak
  have heq := permSupport hp
  exact sp.hitsRim (fun h' => hv (hp.mem_iff.mpr h'))
    (heq ▸ hi.1 : into G (verts P) y i) hh ⟨hj.2,hj.1⟩ (by rwa [←heq]) (by rwa [←heq])

theorem threeBefore (u) (hu : A u) :
    3≤card (into G (regularPool C I B) u) := by
  have hl : inside (into G (wholeRows G C W b) u) (into G (regularPool C I B) u) :=
    fun _ hv => ⟨.inl (h.separation _ hv.1.1),hv.2⟩
  apply Nat.ge_of_not_lt;intro ht
  have he := h.repeatable _ hu
  have hm (j) (hj : middleRows I B j) : ¬adj G u j := by
    intro ha
    have hv := cardStrict hl (show into G (regularPool C I B) u j from ⟨.inr hj,ha⟩)
      (fun h' => h.separation _ h'.1.1 (h.trace.cost.inI _ hj.1))
    omega
  have hh := h.donors
  obtain ⟨y,hy,hne,hrep⟩ := h.repeatedAfter h.twice hu (by have := cardMono hl;omega)
  have hd : diffV A (into G (verts C) y) u := ⟨hu,hne⟩
  obtain ⟨z,hz⟩ := offWitness (h.trace.cost.marks.trans hy.2.symm) hd
  obtain ⟨I',B',w',L',r',h'⟩ := h.fromRow hy
  have h₁ := h.economical h' hrep
  have hk := h.oneChange hy
  have hs : inside (middleRows I B) (middleRows I' B') := by
    intro j hj
    apply h.trace.keepMid h'.trace hj
    intro a ha he
    apply Classical.byContradiction;intro h'
    exact hm j hj ((unitSame hk ⟨ha,h'⟩ hd) ▸ he)
  have := h.limits
  obtain ⟨t,h₀,h₂⟩ := h.trace.newMid h'.trace (by omega) hk h.isolated
    (h.deepChange hy hd hm hz) hz.1
  have := cardStrict hs h₀ h₂
  have := h.trace.sharedCount
  have := h'.trace.sharedCount
  omega
end ChoiceRoof

end
end MixedForest
