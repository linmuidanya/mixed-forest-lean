import MixedForest.LastRoot

/-! # A length k−1 opening in the last core and a fresh two-color completion -/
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


theorem cardMinAfter (A : VSet n) (x : Fin n) : card A ≤ card (without A x)+1 := by
  by_cases hx : A x
  · have := removeOneCard hx;omega
  rw [show without A x=A from by funext i;apply propext;unfold without;grind]
  omega

theorem pairSpokeForced (hr : rep c R) (h₂ : 2∈F)
    (hl : 3 ≤ card B) (hs : card B + 3 = F.sum)
    (hd : chooseTwo (card B) + 5 ≤ countIn R B + card B)
    (hm : 4 ≤ card (outside B)) (hc : chooseTwo (card B)+2 ≤ UsesColors c) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction; intro ho
  have he : ∀ i j x y, ¬B i → ¬B j → ¬B x → B y → i≠j → free i j x →
      col c i j=col c x y := by
    intro i j x y hi hj hx hy hij ha
    exact Classical.byContradiction fun h => ho (pairSpoke hr h₂ hl hs hd hi hj hx hy hij ha h)
  obtain ⟨x,hx⟩ := cardPos (show 0<card (outside B) by omega)
  obtain ⟨y,hy⟩ := cardPos (show 0<card B by omega)
  have same : ∀ i j, ¬B i → B j → col c i j=col c x y := by
    intro i j hi hj
    have := cardMinAfter (outside B) x
    have := cardMinAfter (without (outside B) x) i
    obtain ⟨a,b,ha,hb,hab⟩ := twoVerts
      (show 2≤card (without (without (outside B) x) i) by omega)
    exact (he a b i j ha.1.1 hb.1.1 hi hj hab ⟨Ne.symm ha.2,Ne.symm hb.2⟩).symm.trans
      (he a b x y ha.1.1 hb.1.1 hx hy hab ⟨Ne.symm ha.1.2,Ne.symm hb.1.2⟩)
  have h := offCore (S:=B) hr [col c x y] (by
    intro e hn
    rw [List.mem_singleton,edgeCol c e]
    unfold endsIn at hn
    by_cases hi : B e.val.1
    · rw [colSym];exact same _ _ (fun h => hn ⟨hi,h⟩) hi
    by_cases hj : B e.val.2
    · exact same _ _ hi hj
    have := cardMinAfter (outside B) e.val.1
    have := cardMinAfter (without (outside B) e.val.1) e.val.2
    obtain ⟨a,ha⟩ := cardPos
      (show 0<card (without (without (outside B) e.val.1) e.val.2) by omega)
    exact (he _ _ a y hi hj ha.1.1 hy (by have := e.property;omega) ⟨ha.1.2,ha.2⟩).trans (same _ _ ha.1.1 hy))
  have := countCap (EvenForest.discard c R [col c x y]) B
  simp only [List.length_singleton] at h
  omega

variable {s : Nat}
namespace CoreJoin
variable (h : CoreJoin c F q b η k s w G U W R L u v)
include h

theorem finish : False := by
  obtain ⟨B,j₀,a⟩ := h.peel
  obtain ⟨ξ,m,D,μ,hc,hμ⟩ := h.charge a
  obtain ⟨hj,hb,hm,ht⟩ := hc.finalIndex
  have hk := hc.room.2.2.2.2
  have hs := h.kept.level
  have hu := hc.retain
  have ht' := hc.order
  have hl := h.kept.budget
  have hq := h.kept.many
  obtain ⟨x,hx⟩ := cardPos (S:=U) (by omega)
  have hd := h.holdDegree x hx
  have hd' := degreeMono (G:=R) (H:=R) a.retain (fun _ he _ => he) x
  have ha := hc.ratio
  have hr := h.saved.full
  have h₃ := egPathBound (G:=R) (S:=diffV (free u v) L) (k:=3) (by
    intro Q hQ
    cases hy : Q.head? with
    | none => simp [List.head?_eq_none_iff.mp hy]
    | some y =>
      have h₁ := degreeBanIn hr.1 x B [col c x y]
      have h₂ := discardLoss hr.1 B [col c x y]
      simp only [List.length_singleton] at h₁ h₂
      obtain ⟨P,hP,he,hp⟩ := lastRootPath (G:=EvenForest.discard c R [col c x y]) hb hk
        (a.retain _ hx) (by omega) (by rw [hb] at hμ;omega)
      have := h.joinOrder (h.saved.contains _ hx) hQ hy (pathWiden hP a.outer) he
      omega)
  have hm := hc.ready (by omega)
  have h₄ := cardOutside B
  have hn := h.kept.width
  have hv := h.kept.wide
  have hf := h.kept.first
  have he := h.kept.order
  exact h.kept.avoids (pairSpokeForced hr h.kept.pair (by omega : 3≤card B)
    (by omega) (by omega) (by omega) (by rwa [hb]))

end CoreJoin

theorem Critical.edgeFree (h : Critical F n) : 2∉F := by
  intro h₂
  obtain ⟨c,q,b,η,k,s,w,G,U,W,a⟩ := h.kept h₂
  obtain ⟨R,L,u,v,hj⟩ := a.pick
  exact hj.finish


/-- Reduction to the finite interval without a literal edge or a triple.
There is no induction hypothesis or unformalized packing lemma in this equivalence. -/
theorem classification_iff_short_window :
    MixedClassification ↔
      ∀ {n F q b η} {c : Coloring n} {𝒯 G C}, 2≤q → evenCount F≤2 →
        ShortWindow c F q b η 𝒯 G C → False := by
  constructor
  · intro h n F q b η c 𝒯 G C _ _ a
    have hl := arWitness a.avoids
    rw [h n F a.mixed a.fits] at hl
    exact Nat.not_lt_of_le hl a.colors
  intro h
  apply Classical.byContradiction; intro hn
  obtain ⟨n,F,a⟩ := criticalExists hn
  have h₂ := a.edgeFree
  obtain ⟨c,𝒯,G,C,t⟩ := a.shortWindow h₂
  have hl := a.atLeastTwoLong h₂
  rw [longer_eq (a.noEdge h₂).1] at hl
  exact h hl a.twoEvens t

end
end MixedForest
