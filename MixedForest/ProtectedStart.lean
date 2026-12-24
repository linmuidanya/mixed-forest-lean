import MixedForest.ExchangeDegree

/-! # An exterior seed off an arbitrary protected set -/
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

theorem fourInSet (hr : rep c G) (hη : η≤1)
    (hy : inside Y (outside A)) (he : inside Y (enabled G A))
    (hT : inside Y T) (hi : T i) (hk : 4≤card (into G Y i)) :
    ∃ R, rep c R ∧ Starts R A T (allV n) η ∧ Changed G A R := by
  obtain ⟨x,y,hx,hy',hne⟩ := twoVerts (A:=into G Y i) (by omega)
  obtain ⟨R,hR,ha,hs⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  have hxy : adj R x y := ha (x,y) (by simp)
  change subgraph (EvenForest.discard c G [col c x y]) R at hs
  have hh := (afterSingleColor hr.1 hs A Y).2 i
  obtain ⟨u,hu,hux,huy⟩ := moreThanTwoRows (S:=into R Y i) (by omega) x y
  have ch : Changed G A R :=
    afterCross (a:=col c x y) hr.1 (fun _ h => hs _ ⟨h.1.1,h.2⟩)
  have good (z) (hz : Y z) : 2≤card (into R A z) := by
    have := ch.fromRow z (hy z hz)
    have : 3≤card (into G A z) := he _ hz
    omega
  refine ⟨R,hR,?_,ch⟩
  by_cases h : η=0
  · subst η
    exact edgeStarts (hT _ hx.1) (hT _ hy'.1) hi (hT _ hu.1)
      hxy hu.2 (adjNe hx.2).symm hux.symm (adjNe hy'.2).symm huy.symm
      (good _ hy'.1) (good _ hu.1)
  have : η=1 := by omega
  subst η
  obtain ⟨j,hj,hju⟩ := cardPos (Nat.lt_of_lt_of_le (by decide : 0<2) (good _ hu.1))
  by_cases h : col c i y≠col c x y
  · have hiy := adjAfterOne hs hy'.2 h
    exact .four (path4 (hT _ hx.1) (hT _ hy'.1) hi (hT _ hu.1) hxy
      (adjSym hiy) hu.2 (adjNe hx.2).symm hux.symm huy.symm) rfl rfl hju hj trivial
  have hix := adjAfterOne hs hx.2 (fun hc =>
    hne (spokeUnique hr.1 hx.2 hy'.2 (hc.trans (not_not.mp h).symm)))
  exact .four (path4 (hT _ hy'.1) (hT _ hx.1) hi (hT _ hu.1) (adjSym hxy)
    (adjSym hix) hu.2 (adjNe hy'.2).symm huy.symm hux.symm) rfl rfl hju hj trivial


theorem Starts.larger {H₀ : VSet n} (h : Starts G A Y H₀ η)
    (hs : inside Y T) : Starts G A T H₀ η := by
  cases h with
  | four hh h₄ he ha hi hb => exact .four (pathWiden hh hs) h₄ he ha hi hb
  | two hx hy hu hv ha hb h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ =>
    exact .two (hs _ hx) (hs _ hy) (hs _ hu) (hs _ hv) ha hb h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁

open Easy

theorem cheaperStarts (hr : rep c G) (ht : inside T (outside A))
    (hη : η≤1) (hs : 5+card (dimRows G A)≤card T)
    (he : 1+η+3*card (dimRows G A)+chooseTwo (card (dimRows G A))<countIn G T) :
    ∃ R, rep c R ∧ Starts R A T (allV n) η ∧ Changed G A R := by
  let X : VSet n := fun i => T i ∧ dimRows G A i
  let Y := diffV T X
  have hx : inside X T := fun _ h => h.1
  have hy := diff_in T X
  have hu : inside Y (outside A) := fun _ h => ht _ h.1
  have hv : inside Y (enabled G A) :=
    fun _ h => Classical.byContradiction (fun hh => h.2 ⟨h.1,ht _ h.1,hh⟩)
  have hX := cardMono (show inside X (dimRows G A) from fun _ h => h.2)
  by_cases h : 2+η≤countIn G Y
  · have hh : card X + card Y=card T := cardSubtract hx
    obtain ⟨R,hr',hR,hC⟩ := enabledStarts hr hu hv hη (by omega) h
    exact ⟨R,hr',hR.larger hy,hC⟩
  have : ∃ i,X i ∧ 4≤card (into G Y i) := by
    apply Classical.byContradiction;intro hn
    have hp := contactsMax (G:=G) (A:=X) (B:=Y) (k:=3) (cutApart _ _)
      (by intro i hi;have : ¬4≤card (into G Y i) := fun h => hn ⟨i,hi,h⟩;omega)
    have : countIn G T=countIn G X+countIn G Y+contacts G X Y := splitRect G hx
    have := countCap G X
    have := chooseMonotone hX
    omega
  obtain ⟨i,hi,hi'⟩ := this
  exact fourInSet hr hη hu hv hy (hx _ hi) hi'

end
end MixedForest
