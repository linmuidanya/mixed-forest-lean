import MixedForest.BottomNumbers

/-! # Rigidity of the four-vertex path bound -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


theorem meetSet (hc : connected G S) (hi : inside A S) (ha : 0<card A)
    (hl : card A<card S) : ∃ x, S x ∧ ¬A x ∧ hasRoot G A x := by
  apply Classical.byContradiction;intro he
  obtain ⟨y,hy⟩ := cardPos ha
  have hu := propagate hc (hi y hy) hy (fun i j hai _ hsj ha' =>
    Classical.byContradiction (fun hj => he ⟨j,hsj,hj,i,hai,adjSym ha'⟩))
  have := cardMono hu
  omega

theorem withinCycleTail (hc : cycleOn G S C) (hx : S x) (hr : hasRoot G (verts C) x)
    (hy : x∉C) : hasPath G S (C.length+1) := by
  have hp := pathSingleton G (x:=x) (S:=outside (verts C)) hy
  obtain ⟨Q,hq,hl⟩ := combineSupport (cycleWiden hc (fun _ _ => trivial)) hr hp rfl
  refine ⟨Q,pathWiden hq ?_,hl⟩
  rintro z (hz|hz)
  · exact hc.2.2.1 _ hz
  simpa [show z=x by simpa [verts] using hz] using hx

theorem fourFreeTight {S : VSet n} (h : ¬hasPath G S 4)
    (ht : card S≤countIn G S) : card S%3=0 := by
  by_cases hs : 0<card S
  · obtain ⟨x,hx⟩ := cardPos hs
    obtain ⟨A,ha,hm⟩ := componentAt G hx
    obtain ⟨he,hk⟩ := componentSplit ha
    have hp := connectedSize ha.2.1
    have hn (U) (hi : inside U S) : ¬hasPath G U 4 := by
      rintro ⟨Q,hq,hl⟩
      exact h ⟨Q,pathWiden hq hi,hl⟩
    have hA := egAvoid (by decide) (hn A ha.1)
    have hv := hn (diffV S A) (fun _ h => h.1)
    have hb := egAvoid (by decide) hv
    have ht' : card (diffV S A)≤countIn G (diffV S A) := by omega
    have hh := fourFreeTight hv ht'
    obtain ⟨C,hc,hl⟩ := cycleMax (G:=G) (Nat.le_refl 2) hp (by omega)
    have hC : C.length≤card A := by rw [←cardList hc.1.2.1];exact cardMono hc.1.2.2.1
    have h₁ : C.length≤3 := Nat.le_of_not_gt (fun h' =>
      hn _ ha.1 (pathLengthDown (dcOpen hc.1).1 (by decide) h'))
    have h₂ : card A≤C.length := by
      apply Nat.le_of_not_gt;intro h'
      obtain ⟨y,hy,ht,hr⟩ := meetSet ha.2.1 hc.1.2.2.1
        (by rw [cardList hc.1.2.1];omega) (by rw [cardList hc.1.2.1];omega)
      exact hn _ ha.1 (by rw [show 4=C.length+1 by omega];exact withinCycleTail hc.1 hy hr ht)
    omega
  omega
termination_by card S
decreasing_by omega

theorem blockOutTouch (hB : cycleBlock G C B) (hc : connected G S) (hi : inside B S) :
    contacts G B (diffV S B)≤card (diffV S B) := by
  rw [contacts_comm,←Nat.one_mul (card _)]
  apply contactsMax (fun _ ht hb => ht.2 hb)
  intro x hx
  obtain ⟨A,ha,hy⟩ := componentAt G hx
  obtain ⟨v,hv,-,he⟩ := blockPoint hB.2.1 hc hi ha
  have hu : inside (into G B x) (verts [v]) := by
    intro y hy'
    have := he y x hy'.1 hy (adjSym hy'.2)
    simpa [verts] using this
  have := cardMono hu;rw [cardList (by simp)] at this
  exact this


theorem fiveBlockTight (hi : internalRep c 𝒯 G)
    (hf : crossCount c 𝒯+1≤𝒯.length) (hc : longestCycle G (allV n) C)
    (he : C.length≤5) (hN : 9≤n) (hn : n≤12)
    (hs : 2*n≤UsesColors c) (hs' : 23≤UsesColors c)
    (h : NoString c 9) (hno : ¬HasRainbowCopy c [5,4]) : False := by
  have hg := globalCycleBound hi hf hc
  have h₅ : C.length=5 := by
    by_cases hh : C.length≤4
    · have := Nat.mul_le_mul_right n hh;have := hc.1.1;omega
    omega
  obtain ⟨B,hB⟩ := cycleBlockExists hc
  have hh := globalBranchCost hi hf hB h (by decide) (by decide : 2≤4) (by omega)
  have ht := splitExact (n:=n) (b:=2) (by omega)
  rw [show chooseTwo (2+1)=3 by rfl] at ht
  obtain ⟨hx,hx'⟩ := blockEndpoint hB hh (by decide) (by omega : 2≤n) (by omega)
    (by omega) (by decide) (by omega)
  rw [h₅,show chooseTwo 5=10 by decide] at hx hx'
  obtain ⟨hb,hb'⟩ := hx' (by omega) (by omega)
  obtain ⟨S,hS,hiB⟩ := partContains hi hB.2.1.2.1.2.1
  have ho := hi.2.2.1 _ hS
  have hsc : cycleOn G S C :=
    ⟨hc.1.1,hc.1.2.1,fun x hx => hiB x (hB.2.2 x hx),hc.1.2.2.2⟩
  have hcost := h.offPart (by decide) hi hS hf (dcOpen hsc).1 (by decide : 2≤3) (by omega)
  have hext := blockOutTouch hB ho hiB
  have h₁ : ¬hasPath G (diffV S B) 4 := by
    intro h₄
    obtain ⟨R,hr,hsub⟩ := extendRainbow hi.2.1
    have h₃ : hasPath R B 5 :=
      ⟨C,pathLift (dcOpen (show cycleOn G B C from
        ⟨hc.1.1,hc.1.2.1,hB.2.2,hc.1.2.2.2⟩)).1 hsub,h₅⟩
    obtain ⟨U,hu,hU⟩ := h₄
    exact hno (groupPacking (I:=[5]) (J:=[4]) hr (List.Perm.refl _) (by decide) (by decide)
      (cutApart S B) h₃ (show hasPath R _ 4 from ⟨U,pathLift hu hsub,hU⟩)
      (by decide) (by decide))
  have := splitRect G hiB
  have := cardSubtract hiB
  have := cardLe S
  have := egAvoid (by decide) h₁
  have := fourFreeTight h₁ (by omega)
  omega

end
end MixedForest
