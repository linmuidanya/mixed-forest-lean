import MixedForest.SideRoot

/-! # Joining paths across a cut vertex -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {I : List Nat} {A B C : VSet n}

theorem sideArm (h : component G (without (allV n) v) A)
    (hc : connected G (allV n)) (hd : ∀ z, d≤deg G z) (h0 : 5≤d) (hl : card A<2*d) :
    ∃ x P, adj G v x ∧ pathOn G A P ∧ P.head?=some x ∧ P.length=card A := by
  obtain ⟨P,hP,hv,hL⟩ := rootShort h hc hd h0 hl
  have := (cutMinimum h hd).1
  match P with
  | [] => simp at hv
  | [_] => simp at hL;omega
  | z::x::Q =>
    simp at hv;subst z
    obtain ⟨he,hq⟩ := headAdj hP
    have hu := (List.nodup_cons.mp hP.2.1).1
    exact ⟨x,_,he,⟨hq.1,hq.2.1,fun a ha =>
      (hq.2.2.1 _ ha).resolve_left (fun ht => hu (ht ▸ ha)),hq.2.2.2⟩,
      rfl,by simp at hL;simp;omega⟩

theorem laterCut (hr : rep c G) (hf : F.Perm (I++J))
    (h₁ : 0<I.sum) (h₂ : I.sum≤d) (h₃ : 0<J.sum) (h₄ : J.sum≤2*d+1)
    (hn : F.sum≤n) (h0 : 5≤d) (hd : ∀ z, d≤deg G z)
    (hg : connected G (allV n)) (hc : ¬connected G (without (allV n) v)) :
    HasRainbowCopy c F := by
  let S := without (allV n) v
  have wh : card S+1=n := (removeOneCard (X:=allV n) (x:=v) trivial).trans (cardAll _)
  by_cases h : ∃ A, component G S A ∧ 2*d≤card A
  · obtain ⟨A,hA,hs⟩ := h
    obtain ⟨B,hB,hap⟩ := distinctPart hA hc
    have ha : apart B (plusRoot A v) := by
      rintro z hz (rfl|ht)
      · exact (hB.1 _ hz).2 rfl
      exact hap _ ht hz
    exact groupPacking hr hf h₁ h₃ ha
      (pathSufficient hB.2.1.1 (cutMinimum hB hd).2)
      (rootLong hA hg hd (by omega) hs) (by omega) h₄
  have hs (A) (ha : component G S A) : card A<2*d :=
    Nat.lt_of_not_ge fun hi => h ⟨A,ha,hi⟩
  have := perm_total hf;rw [List.sum_append] at this
  obtain ⟨A,hA,-⟩ := componentProper G (S:=S) (by omega) hc
  obtain ⟨B,hB,hap⟩ := distinctPart hA hc
  obtain ⟨P,hP,hx',hp⟩ := rootShort hA hg hd h0 (hs _ hA)
  obtain ⟨y,Q,he,hQ,hy',hq⟩ := sideArm hB hg hd h0 (hs _ hB)
  have hp' : apart (plusRoot A v) B := by
    rintro z (rfl|hz) ht
    · exact (hB.1 _ ht).2 rfl
    exact hap _ hz ht
  have hh := kpJoin (S:=unionV (plusRoot A v) B) (pathWiden (pathReverse hP) (fun _ hv => .inl hv))
    (pathWiden hQ (fun _ hv => .inr hv)) (List.getLast?_reverse.trans hx') hy'
    he (fun _ h1 h2 => hp' _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  have := (cutMinimum hA hd).1;have := (cutMinimum hB hd).1
  apply stitchedPacking hr hf h₁ h₂ h₃ h₄ hn hA hB hap (by omega) _ hh
  · simp [hp,hq];omega
  · simp [hp,hq];omega
  · rintro z hz ((hz'|hz')|hz')
    · exact False.elim (hz.2 hz')
    · exact .inl hz'
    exact .inr hz'
  intro C hC _ _ z hz
  have := (cutMinimum hC hd).2 z hz;omega

theorem laterConnectedOrSplit (hr : rep c G) (hf : IsMixed F)
    (hn : 2∉F) (ht : 3∉F) (ha : 2≤oddCount F)
    (hk : antiRamsey (n-1) F + d ≤ UsesColors c)
    (hd : d+1=matchingBudget F) (hhost : 2*d+3*oddCount F+2≤n) :
    HasRainbowCopy c F := by
  obtain ⟨hb,I,J,hp,h₁,h₂,h₃,h₄⟩ := smallSide hf hn ht rfl hd ha
  have := sum_eq_twice_budget_add_oddCount F
  apply Classical.byContradiction;intro ho
  have hm := soleMinimum hr ho hk
  apply ho
  by_cases hg : connected G (allV n)
  · by_cases hg' : twoConnected G (allV n)
    · exact laterTwoConnected hr hf hk hd hb (by omega) hhost hg'
    obtain ⟨v,hv⟩ : ∃ v, ¬connected G (without (allV n) v) := by
      apply Classical.byContradiction;intro he
      exact hg' ⟨by rw [cardAll];omega,hg,fun x _ => Classical.byContradiction (fun h => he ⟨x,h⟩)⟩
    exact laterCut hr hp (by omega) h₂ h₃ h₄ (by omega) (by omega) hm hg hv
  exact laterApart hr hp (by omega) h₂ h₃ h₄ (by omega) (by omega) hm hg


end
end MixedForest
