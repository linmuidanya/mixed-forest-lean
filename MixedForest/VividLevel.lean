import MixedForest.OneShort

/-! # Excluding a triangle when the first deletion budget is short by one -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d N D : Nat}

theorem vivid.rotate (hv : vivid c x y z) : vivid c y z x := by
  simp [vivid,colSym c z x,colSym c y x] at *
  grind

theorem Trial.noInternal (h : Trial c J N D) (hr : rep c G) (hv : vivid c x y z)
    (hx : deg G x ≤ d) (hy : deg G y ≤ d) (hz : deg G z ≤ d) (hD : 3*d+1 ≤ D) :
    deg G x=d ∧ ¬adj G x y ∧ ¬adj G y z ∧ ¬adj G x z := by
  have h1 := h.triangle hr hv
  split at h1 <;> split at h1 <;> split at h1 <;> first | (exfalso;omega) | exact ⟨by omega,by assumption,by assumption,by assumption⟩

theorem Trial.lowApart (h : Trial c J N D) (hr : rep c G) (hv : vivid c x y z)
    (hx : lowerRows G d x) (hy : lowerRows G d y) (hz : lowerRows G d z)
    (hD : 3*d+1 ≤ D) (hs : spokeRule c G (lowerRows G d)) :
    apart (neighbors G x) (neighbors G y) := by
  have hd := vividNodup hv
  have ht := threeOrder hd
  intro a hxa hya
  have hu := hs a x y hx hy (by simp at hd;grind) (adjSym hxa) (adjSym hya)
  let S := withoutThree x y z
  have he : ∀ e, G e → endsIn S e → c e ≠ col c x y := by
    intro e hg hw
    rcases hu with hu|hu
    · rw [hu,colSym c a x]
      exact absentAway hr.1 hxa (fun h => h.1 rfl) hg hw
    rw [hu,colSym c a y]
    exact absentAway hr.1 hya (fun h => h.2.1 rfl) hg hw
  have ha := h.triple
  have hb := threeDeletion hd G
  rw [repSize hr] at hb
  have hc := discardLoss hr.1 (withoutThree x y z) [col c y z]
  rw [List.length_singleton] at hc
  apply h.avoid
  apply tripleMerged (rainbowSub hr.1 (H:=EvenForest.discard c G [col c y z])
    (fun _ h => h.1)) hv hd
  · intro e f h₁ he' h₂ hf' h1 h2
    have := he _ h₁.1 he'
    have := he _ h₂.1 hf'
    have := h₁.2
    have := h₂.2
    simp at h1 h2
    grind
  unfold lowerRows at hx hy hz
  rw [show card (withoutThree x y z)=n-3 by omega]
  omega

theorem Trial.trianglesAt (h : Trial c J N D) (hr : rep c G)
    (hD : 3*d+1 ≤ D) (hn : D < 3*d+2 → n ≤ 3*d+2)
    (hs : spokeRule c G (lowerRows G d)) :
    noTriangle c (lowerRows G d) := by
  intro x y z hx hy hz hv
  have := h.triangle hr hv
  have ha := hn (by unfold lowerRows at hx hy hz;omega)
  obtain ⟨h1,h4,h5,h6⟩ := h.noInternal hr hv hx hy hz hD
  have h2 := (h.noInternal hr hv.rotate hy hz hx hD).1
  have h3 := (h.noInternal hr hv.rotate.rotate hz hx hy hD).1
  have hxy := h.lowApart hr hv hx hy hz hD hs
  have hyz := h.lowApart hr hv.rotate hy hz hx hD hs
  have hzx := h.lowApart hr hv.rotate.rotate hz hx hy hD hs
  have he : card (unionV (neighbors G x) (neighbors G y)) =
      card (neighbors G x)+card (neighbors G y) := partCardSplit hxy (fun _ => Iff.rfl)
  have hx' : inside (neighbors G x) (withoutThree x y z) := by
    intro a hadj
    exact ⟨(adjNe hadj).symm,fun h => h4 (h ▸ hadj),fun h => h6 (h ▸ hadj)⟩
  have hy' : inside (neighbors G y) (withoutThree x y z) := by
    intro a hadj
    exact ⟨fun h => h4 (adjSym (h ▸ hadj)),(adjNe hadj).symm,fun h => h5 (h ▸ hadj)⟩
  have hz' : inside (neighbors G z) (withoutThree x y z) := by
    intro a hadj
    exact ⟨fun h => h6 (adjSym (h ▸ hadj)),fun h => h5 (adjSym (h ▸ hadj)),(adjNe hadj).symm⟩
  have ht := disjointCard (S:=unionV (neighbors G x) (neighbors G y))
    (T:=neighbors G z) (fun _ hu hu' => hu.elim (hzx _ hu') (fun h' => hyz _ h' hu'))
    (fun _ h' => h'.elim (hx' _) (hy' _)) hz'
  have := threeOrder (vividNodup hv)
  unfold deg at h1 h2 h3
  omega

theorem Trial.levelOne (h : Trial c J N D) (hb : Balanced c G) (hd : 5 ≤ d)
    (hD : 3*d+1 ≤ D) (hn : D < 3*d+2 → n ≤ 3*d+2)
    (h₀ : N+2*d ≤ D+4) (h₁ : D+3 < N+2*d → N=2*d ∧ n ≤ N+5) : Level c G d := by
  have hs : spokeRule c G (lowerRows G d) := by
    by_cases ht : N+2*d ≤ D+3
    · exact h.spokeRuleAt hb.full ht
    obtain ⟨hs,hN⟩ := h₁ (by omega)
    exact h.spokeRuleShort hb hd hs h₀ hN
  exact ⟨h.trianglesAt hb.full hD hn hs,hs⟩

end
end MixedForest
