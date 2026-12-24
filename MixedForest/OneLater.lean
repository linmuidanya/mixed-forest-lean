import MixedForest.OneSplit

/-! # Forward propagation for the remaining one-odd groups -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {I : List Nat} {A B C : VSet n}

theorem thirdForShort (hr : rep c G) (hc : connected G (allV n))
    (ha : component G (without (allV n) v) A) (hb : component G (without (allV n) v) B)
    (hu : component G (without (allV n) v) C)
    (hab : apart A B) (hac : apart A C) (hbc : apart B C)
    (hd : ∀ z, d≤deg G z) (h0 : 3≤d)
    (hs : ∀ U, component G (without (allV n) v) U → card U≤2*(d-1))
    (hf : F.Perm (I++J)) (hi : 0<I.sum) (hj : 0<J.sum) (hh : J.sum ≤ 2*d-1)
    (hC : I.sum≤card C) : HasRainbowCopy c F := by
  have hp := sharedTwoSides hc ha hb hab hd h0 (hs _ ha) (hs _ hb)
  have := (cutMinimum ha hd).1;have := (cutMinimum hb hd).1
  obtain ⟨x,hx⟩ := hu.2.1.1
  obtain ⟨hL,hM⟩ := cutMinimum hu hd
  obtain ⟨P,hP,_,he⟩ := openMin hM hx (by omega) (hs _ hu)
  have hap : apart C (plusRoot (unionV A B) v) := by
    rintro z hz (rfl|ht|ht)
    · exact (hu.1 _ hz).2 rfl
    · exact hac _ ht hz
    exact hbc _ ht hz
  exact groupPacking hr hf hi hj hap ⟨_,hP,he⟩ hp hC (by omega)

theorem cutTwoGroups (hr : rep c G) (hf : F.Perm (I++J))
    (h₁ : 0<I.sum) (h₂ : I.sum≤d+1) (h₃ : 0<J.sum) (h₄ : J.sum≤2*d-1)
    (hn : F.sum≤n) (h0 : 3≤d) (hd : ∀ z, d≤deg G z)
    (hg : connected G (allV n)) (hc : ¬connected G (without (allV n) v)) :
    HasRainbowCopy c F := by
  let S := without (allV n) v
  have wh : card S+1=n := (removeOneCard (X:=allV n) (x:=v) trivial).trans (cardAll _)
  by_cases h : ∃ A, component G S A ∧ 2*d-1≤card A
  · obtain ⟨A,hA,hs⟩ := h
    obtain ⟨B,hB,hap⟩ := distinctPart hA hc
    have ha : apart (plusRoot B v) A := by
      rintro z (rfl|ht) hz
      · exact (hA.1 _ hz).2 rfl
      exact hap _ hz ht
    exact groupPacking hr hf h₁ h₃ ha (sideWithRoot hg hB hd)
      (minPath hA.2.1 (by omega) (cutMinimum hA hd).2) h₂ (by omega)
  have hs (A) (ha : component G S A) : card A≤2*(d-1) := by
    have : ¬2*d-1≤card A := fun hi => h ⟨A,ha,hi⟩;omega
  have := perm_total hf;rw [List.sum_append] at this
  obtain ⟨A,hA,-⟩ := componentProper G (S:=S) (by omega) hc
  obtain ⟨B,hB,hap⟩ := distinctPart hA hc
  by_cases hm : n≤card A+card B+1
  · have hp := sharedTwoSides hg hA hB hap hd h0 (hs _ hA) (hs _ hB)
    exact (Packs.fromLong hp (by omega : 0<F.sum) (by omega)).rainbowCopy hr
  obtain ⟨C,hC,hac,hbc⟩ := thirdPart hA hB hap (by omega)
  by_cases ha : I.sum≤card A
  · exact thirdForShort hr hg hB hC hA hbc (fun _ h k => hap _ k h)
      (fun _ h k => hac _ k h) hd h0 hs hf h₁ h₃ h₄ ha
  have := (cutMinimum hA hd).1
  exact allTightSides hr hB hC hA hbc (fun _ h k => hap _ k h)
    (fun _ h k => hac _ k h) hd h0 (by omega) hf (by omega) h₃ h₄

theorem oneGapOrders (h : IsMixed F) (h₂ : 2∉F) (h₃ : 3∉F) (hq : oddCount F=1)
    (hd : d+1=matchingBudget F) :
    3≤d ∧ (d=3 → F.Perm [5,4]) ∧
    ∃ I J, F.Perm (I++J) ∧ 4≤I.sum ∧ I.sum≤d+1 ∧ d+2≤J.sum ∧ J.sum≤2*d-1 := by
  obtain ⟨E,O,hp,he,ho,-,hl,-⟩ := splitParity F
  have hmin (u) (hu : u∈F) : 4≤u := by
    have := h.1 _ hu
    have : u≠2 := fun hh => h₂ (hh ▸ hu)
    have : u≠3 := fun hh => h₃ (hh ▸ hu);omega
  have hm (u) (hu : u∈E) : 4≤u := hmin _ (hp.mem_iff.mpr (List.mem_append_left _ hu))
  have hO := sumAtLeast (F:=O) (d:=5) (by
    intro u hu
    have := hmin _ (hp.mem_iff.mpr (List.mem_append_right _ hu));have := ho _ hu;omega)
  have hE := sumAtLeast hm
  have := h.sizes.2.2.2
  have := hp.length_eq;rw [List.length_append] at this
  have := perm_total hp;rw [List.sum_append] at this
  have := sum_eq_twice_budget_add_oddCount F
  refine ⟨by omega,?_,?_⟩
  · intro hd'
    have hE' : E=[4] := by
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show E.length=1 by omega)
      subst E;simp at *;omega
    have hO' : O=[5] := by
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show O.length=1 by omega)
      subst O;simp at *;omega
    rw [hE',hO'] at hp;exact hp.trans (List.Perm.swap _ _ _)
  by_cases het : E.sum≤d+1
  · exact ⟨E,O,hp,by omega,by omega,by omega,by omega⟩
  exact ⟨O,E,hp.trans List.perm_append_comm,by omega,by omega,by omega,by omega⟩


theorem laterSingleOdd (hr : rep c G) (hf : IsMixed F)
    (h₂ : 2∉F) (h₃ : 3∉F) (hq : oddCount F=1)
    (hk : antiRamsey (n-1) F+d ≤ UsesColors c)
    (hd : d+1=matchingBudget F) (hn : 2*d+5≤n) : HasRainbowCopy c F := by
  obtain ⟨h0,h5,I,J,hp,hi,hI,hj,hJ⟩ := oneGapOrders hf h₂ h₃ hq hd
  have := sum_eq_twice_budget_add_oddCount F
  apply Classical.byContradiction;intro ha
  have hm := soleMinimum hr ha hk
  apply ha
  by_cases hc : connected G (allV n)
  · by_cases ht : twoConnected G (allV n)
    · by_cases hb : 4≤d
      · exact laterTwoConnected hr hf hk hd (by omega) (by omega) (by omega) ht
      have hl := h5 (by omega)
      have hy : ¬hasPath G (allV n) F.sum := fun hh =>
        ha ((Packs.fromLong hh (by omega) (Nat.le_refl _)).rainbowCopy hr)
      obtain ⟨C,hC,hL⟩ := circumferenceMin ht (by omega : 1≤d)
        (by rw [cardAll];omega) (fun x _ => by rw [ambientDegree];exact hm x)
      obtain ⟨f,h⟩ := oriented hC
      have hu := connectedCycleRoom hc hC.1 (by omega) (by omega) hy
      by_cases hi' : noCross G (outside (verts C)) (outside (verts C))
      · obtain ⟨A,hA,he⟩ := h.largeIndependent hi' hm (by omega) (by omega) (by omega)
        exact exclusiveRows hr hf (by omega) hA (by omega)
      exact rainbowContain (perm_contained hl)
        (sixTailAndSpoke hr hc (by intro z;have := hm z;omega) (by omega) hC.1 (by omega) hi')
    obtain ⟨v,hv⟩ : ∃ v, ¬connected G (without (allV n) v) := by
      apply Classical.byContradiction;intro he
      exact ht ⟨by rw [cardAll];omega,hc,fun x _ => Classical.byContradiction (fun h => he ⟨x,h⟩)⟩
    exact cutTwoGroups hr hp (by omega) hI (by omega) hJ (by omega) h0 hm hc hv
  exact apartTwoGroups hr hp (by omega) hI (by omega) hJ (by omega) h0 hm hc

theorem onePropagation {n : Nat} (h : IsMixed F) (h2 : 2∉F) (h3 : 3∉F) (hq : oddCount F=1)
    (core : ∀ u, F.sum≤u → inBand F u → antiRamsey u F=mixedValue u F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases hv : inBand F n
  · exact core n hn hv
  let d := matchingBudget F-1
  have := h.sizes.1
  have he : d+1=matchingBudget F := by unfold d;omega
  have hb := (oneGapOrders h h2 h3 hq he).1
  have hN := sum_eq_twice_budget_add_oddCount F
  have hl : chooseTwo (F.sum-2)≤splitValue (n-1) (matchingBudget F-2)+soleExtra F :=
    Nat.le_of_not_gt hv
  have hz : 2*d+3*oddCount F+2≤n := by
    apply hostRoom (by omega) (by omega)
    rw [show 2*d+oddCount F=F.sum-2 by omega,show d-1=matchingBudget F-2 by omega]
    unfold soleExtra at hl;split at hl <;> omega
  have hp := onePropagation h h2 h3 hq core (n:=n-1) (by omega)
  have hu := splitStep (show matchingBudget F-2<n by omega)
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ h hn)
  intro c ha
  apply Nat.le_of_not_gt;intro ha'
  obtain ⟨G,hG⟩ := getRep c
  apply ha
  apply laterSingleOdd hG h h2 h3 hq _ he (by omega)
  rw [hp,mixedValue_general (.inl h2)]
  rw [mixedValue_general (.inl h2)] at ha'
  simp only [show F.contains 2=false by simp [h2],Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at ha' ⊢
  unfold soleExtra at hl;omega
termination_by n
decreasing_by omega

theorem noPairPropagation (h : IsMixed F) (h2 : 2∉F) (h3 : 3∉F)
    (core : ∀ u, F.sum≤u → inBand F u → antiRamsey u F=mixedValue u F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  have := count_odd_pos.mpr h.2.1
  by_cases hq : oddCount F=1
  · exact onePropagation h h2 h3 hq core hn
  exact forwardPropagation h h2 h3 (by omega) core hn

end
end MixedForest
