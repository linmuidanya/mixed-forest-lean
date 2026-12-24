import MixedForest.ChordRows

/-! # Missing pairs charged to one orientation and the undebited remainder -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


variable {I : VSet n} {κ : Nat}

theorem reverseGap (h : card I=card B) : card (diffV I B)=card (diffV B I) := by
  let U : VSet n := fun i => I i ∧ B i
  have h₁ := cardSubtract (show inside U I from fun _ h => h.1)
  have h₂ := cardSubtract (show inside U B from fun _ h => h.2)
  have ha : diffV I U=diffV I B := by funext i;apply propext;simp [diffV,U];grind
  have hb : diffV B U=diffV B I := by funext i;apply propext;simp [diffV,U];grind
  rw [ha] at h₁
  rw [hb] at h₂
  omega

theorem gapRoom (h : inside I S) (ha : inside B S) :
    card I + card (diffV B I) ≤ card S := by
  have := cardSubtract h
  have := cardMono (show inside (diffV B I) (diffV S I) from fun _ hx => ⟨ha _ hx.1,hx.2⟩)
  omega

def gapLoss (κ w : Nat) := if w=1 then 2*κ else w*(κ+1-w)

namespace EndsCharge
variable (h : EndsCharge G S A I B p)
include h

theorem room (hw : card (diffV I B)=w) :
    w≤p ∧ 2*p+w≤card S := by
  have hs : inside (unionV I (diffV B I)) S := fun _ hi =>
    hi.elim (h.inI _) (fun hb => h.inJ _ hb.1)
  have ht := sizeDisjoint (cutApart B I)
  have hd : apart A (unionV I (diffV B I)) :=
    fun i hi hx => hx.elim (h.leftGap i hi) (fun hb => h.rightGap i hi hb.1)
  have hg := sizeDisjoint hd
  have := cardMono (show inside (unionV A (unionV I (diffV B I))) S from
    fun _ hi => hi.elim (h.inA _) (hs _))
  have := reverseGap (h.left.trans h.right.symm)
  have := cardMono (show inside (diffV I B) I from fun _ hx => hx.1)
  have := h.left;have := h.marks
  omega

theorem exceptionalCost (hw : card (diffV I B)=w) (hc : card S=2*p+κ) :
    2*contacts G (diffV I B) (diffV S I)≤
      2*p*w + (if w=1 then 2*κ else w*κ) := by
  have hs : apart (diffV I B) (diffV S I) := fun _ hi hu => hu.2 hi.1
  by_cases hl : 2≤w
  · have hp := pairAverage (G:=G) hs (by omega) (m:=card S) (by
      intro i j hi hj he
      have ha (z) : card (into G (diffV S I) z)≤card (into G S z) :=
        cardMono (fun _ hx => ⟨hx.1.1,hx.2⟩)
      exact Nat.le_trans (Nat.add_le_add (ha i) (ha j)) (h.pair _ _ hi.1 hj.1 he))
    rw [hw,hc] at hp
    rw [ite_eq_right (show w≠1 by omega)]
    have hq := Nat.mul_le_mul_left ((2*p+κ)%2) hl
    have hu := congrArg (·*w) (show 2*((2*p+κ)/2)+(2*p+κ)%2=2*p+κ by omega)
    grind
  have hb := contactsMax (G:=G) hs (k:=card (diffV S I))
    (fun _ _ => cardMono (fun _ hx => hx.1))
  rw [hw,show card (diffV S I)=p+κ by
    have := cardSubtract h.inI;have := h.left;omega] at hb
  by_cases hz : w=0
  · simp [hz] at hb ⊢;omega
  rw [show w=1 by omega] at hb ⊢
  simp at hb ⊢;omega

theorem successorCost (hw : card (diffV I B)=w) (hc : card S=2*p+κ) :
    2*contacts G I (diffV S I)≤2*p*p + (if w=1 then 2*κ else w*κ) := by
  have ht : inside (diffV I B) I := fun _ hx => hx.1
  have hu := contactsMax (G:=G) (A:=diffV I (diffV I B)) (B:=diffV S I)
    (fun _ hi hr => hr.2 hi.1) (k:=p) (fun i hi => by
      have hx : B i := Classical.byContradiction fun h' => hi.2 ⟨hi.1,h'⟩
      exact Nat.le_trans (cardMono (fun _ hv => ⟨hv.1.1,hv.2⟩)) (h.regular i hi.1 hx))
  have ha := h.exceptionalCost hw hc
  have he := cardSubtract ht
  rw [hw,h.left] at he
  have := congrArg (p*·) he
  rw [contacts_split G ht (cutApart S I)]
  grind

theorem remaining (hw : card (diffV I B)=w) :
    chooseTwo w≤missing G (diffV S I) := by
  have ht : inside (diffV B I) (diffV S I) := fun _ hh => ⟨h.inJ _ hh.1,hh.2⟩
  have hg : noCross G (diffV B I) (diffV B I) := fun _ _ hi hj => h.other _ _ hi.1 hj.1
  have ht' := missesContained G ht
  have h' := missingEq G (diffV B I)
  rw [hg.insideZero,←reverseGap (h.left.trans h.right.symm),hw] at h'
  omega

theorem orientedCost (hw : card (diffV I B)=w) (hc : card S=2*p+κ) :
    2*chooseTwo p + 2*p*κ + 2*(missing G (diffV S I)-chooseTwo w)
      ≤ 2*missing G S + gapLoss κ w := by
  have he := splitRect G h.inI
  rw [h.clean.insideZero] at he
  have hr := h.remaining hw
  have hp := h.successorCost hw hc
  have hh := missingEq G S
  have hf := missingEq G (diffV S I)
  rw [show card (diffV S I)=p+κ by have := cardSubtract h.inI;have := h.left;omega] at hf
  rw [hc] at hh
  have := twiceChoose p
  have := twiceChoose w
  have := twiceChoose (p+κ)
  have := twiceChoose (2*p+κ)
  have hs := Nat.sub_add_cancel hr
  have h₁ := h.room hw
  have ht := congrArg (w*·) (show κ+1-w+w=κ+1 by omega)
  unfold gapLoss
  split <;> grind
end EndsCharge


theorem gapLossUpper (h : w≤κ) :
    4*gapLoss κ w≤max (8*κ) ((κ+1)*(κ+1)) := by
  unfold gapLoss
  split
  · omega
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have he := Nat.sub_add_cancel (by omega : w≤κ+1)
  generalize κ+1-w=z at *
  rw [←he]
  rcases Nat.le_total w z with hz|hz
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hz
    have := Nat.zero_le (e*e)
    grind
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hz
  have := Nat.zero_le (e*e)
  grind

theorem EndsCharge.chord (h : EndsCharge G S A I B p) (hc : card S=2*p+κ) :
    8*chooseTwo p+8*p*κ ≤ 8*missing G S+max (8*κ) ((κ+1)*(κ+1)) := by
  have := h.orientedCost rfl hc
  have := h.room rfl
  have hh := gapLossUpper (show card (diffV I B)≤κ by omega)
  have he : 8*p*κ=4*(2*p*κ) := by grind
  omega

theorem EndsCharge.lowChord (h : EndsCharge G S A I B p)
    (hp : 2≤p) (hm : 4*p≤card S+1) :
    p*card S≤2*missing G S+2*p+2 := by
  let κ := card S-2*p
  let w := card (diffV I B)
  have hh := h.room (show card (diffV I B)=w by rfl)
  have hc : card S=2*p+κ := by unfold κ;omega
  have hi := h.orientedCost (show card (diffV I B)=w by rfl) hc
  have he : gapLoss κ w ≤ p*(κ+1-p)+2 := by
    have h₀ := Nat.sub_add_cancel (by omega : p≤κ+1)
    unfold gapLoss
    split
    · have hu := Nat.mul_le_mul_right (κ+1-p) hp
      have hs := Nat.mul_le_mul_right (p-2) (show p≤κ+1-p by omega)
      have h₁ := Nat.sub_add_cancel hp
      generalize p-2=v at *
      generalize κ+1-p=r at *
      subst p
      grind
    have hu := Nat.mul_le_mul_left (p-w) (show w≤κ+1-p by omega)
    have h₁ := Nat.sub_add_cancel hh.1
    have h₂ := Nat.sub_add_cancel (by omega : w≤κ+1)
    have h₃ := congrArg (w*·) h₂
    have h₄ := congrArg (w*·) h₀
    have hv := congrArg (w*·) h₁
    have h₅ := congrArg (·*(κ+1-p)) h₁
    grind
  have hg := congrArg (p*·) (Nat.sub_add_cancel (by omega : p≤κ+1))
  have hh' := twiceChoose p
  rw [hc]
  grind


theorem EndsCharge.remainder (h : EndsCharge G S A I B p)
    (hw : card (diffV I B)=w) (hc : card S=2*p+κ) (hU : inside U (diffV S I)) :
    2*chooseTwo p+2*p*κ+2*missing G U ≤
      2*missing G S+gapLoss κ w+2*chooseTwo (min w (card U)) := by
  have ht : inside (diffV B I) (diffV S I) := fun _ hh => ⟨h.inJ _ hh.1,hh.2⟩
  have hg : noCross G (diffV B I) (diffV B I) := fun _ _ hi hj => h.other _ _ hi.1 hj.1
  have ht' := missOverlap G ht hU
  have h' := missingEq G (diffV B I)
  rw [hg.insideZero,←reverseGap (h.left.trans h.right.symm),hw] at h'
  rw [←reverseGap (h.left.trans h.right.symm),hw] at ht'
  have := h.orientedCost hw hc
  omega

theorem gapPresent (h : Orbit G S C f) (ha : inside A (verts C))
    (hi : I=forward f A) (hj : B=forward g A)
    (hfg : ∀ x∈C, f (g x)=x) (hp : 0<card A)
    (hs : 2*card A<C.length) : 0<card (diffV I B) := by
  apply Nat.lt_of_not_ge;intro h₀
  have hh : inside I B := by
    intro x hx
    apply Classical.byContradiction;intro hn
    have := removeOneCard (show diffV I B x from ⟨hx,hn⟩)
    omega
  subst I B
  have hf : ∀ z, unionV A (forward f A) z → unionV A (forward f A) (f z) := by
    rintro z (hz|hz)
    · exact Or.inr ⟨_,hz,rfl⟩
    obtain ⟨i,hi,rfl⟩ := hh _ hz
    exact Or.inl (by rwa [hfg i (ha i hi)])
  obtain ⟨v,hv⟩ := cardPos hp
  have hh := cardMono (h.round (ha _ hv) (.inl hv) hf)
  rw [cardList h.best.1.2.1] at hh
  have hi := sizeIntersect A (forward f A)
  rw [h.arcSize ha] at hi
  omega

end
end MixedForest
