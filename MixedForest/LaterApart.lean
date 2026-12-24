import MixedForest.SideTools

/-! # A host stitch in a disconnected full representative -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {I : List Nat} {A B C : VSet n}

theorem ambientPart (hd : ∀ z, d≤deg G z)
    (h : component G (allV n) A) : ∀ z, A z → d≤degreeIn G A z := by
  intro z hz;rw [componentDegree h hz,ambientDegree];exact hd _

theorem afterBanPart (hr : rep c G) (hd : ∀ z, d≤deg G z)
    (ha : component G (allV n) A)
    {i : Nat} (hs : subgraph (EvenForest.discard c G [i]) R) :
    ∀ z, A z → d≤degreeIn R A z+1 := by
  intro z hz
  have h₁ := ambientPart hd ha z hz
  have h₂ := degreeBanIn hr.1 z A [i]
  have h₃ : degreeIn (EvenForest.discard c G [i]) A z≤degreeIn R A z := by
    apply cardMono;intro u hu
    obtain ⟨he,hz',hu'⟩ := indAdj.mp hu
    obtain ⟨e,he,he'⟩ := he
    exact indAdj.mpr ⟨⟨e,he,hs _ he'⟩,hz',hu'⟩
  simp at h₂;omega

theorem cycleOneBan (hr : rainbow c G) (hc : 3≤card S)
    (hd : ∀ z, S z → d≤degreeIn G S z) (hh : 4≤d) (hl : card S≤2*d) (i : Nat) :
    hasCycle (EvenForest.discard c G [i]) S (card S) := by
  apply Classical.byContradiction;intro hn
  obtain ⟨j,A,hc,hi,ha,hA,ht⟩ := cycleObstruction hc hn
  obtain ⟨x,hx⟩ := cardPos ha
  have := degreeBanIn hr x S [i];simp at this
  have := hd _ (hA _ hx);have := ht _ hx
  have hG := minCharge hA (k:=d) (fun x hx => hd x (hA x hx))
  have hR := lowCharge hA ht
  have he := monoCount (H:=G) (G:=EvenForest.discard c G [i]) (fun _ h => h.1) (diffV S A)
  have hS := discardLoss hr S [i]
  have hB := discardLoss hr A [i]
  simp at hS hB
  have := Nat.mul_le_mul_right (card A) (show j+1≤d by omega)
  rw [Nat.add_mul,Nat.one_mul] at this;omega

theorem banPartPath (hr : rep c G) (hd : ∀ z, d≤deg G z)
    (ha : component G (allV n) A) (hx : A x)
    (hd' : 4≤d) (hl : card A≤2*d)
    {i : Nat} (hs : subgraph (EvenForest.discard c G [i]) R) :
    ∃ P, pathOn R A P ∧ P.head?=some x ∧ P.length=card A := by
  have hh := ambientPart hd ha
  have hc := degree_lt_card G hx
  have := hh _ hx
  have hp := cycleOneBan hr.1 (by omega : 3≤card A) hh (by omega) hl i
  obtain ⟨P,hP,hx',hu⟩ := pathOrder hp hx (by omega) (Nat.le_refl _)
  exact ⟨P,⟨hP.1,hP.2.1,hP.2.2.1,fun e he => hs e (hP.2.2.2 e he)⟩,hx',hu⟩

theorem laterApart (hr : rep c G) (hf : F.Perm (I++J))
    (h₁ : 0<I.sum) (h₂ : I.sum≤d) (h₃ : 0<J.sum) (h₄ : J.sum≤2*d+1)
    (hn : F.sum≤n) (h0 : 4≤d) (hd : ∀ z, d≤deg G z)
    (hc : ¬connected G (allV n)) : HasRainbowCopy c F := by
  by_cases h : ∃ A, component G (allV n) A ∧ 2*d+1≤card A
  · obtain ⟨A,hA,hs⟩ := h
    obtain ⟨B,hB,hap⟩ := distinctPart hA hc
    exact groupPacking hr hf h₁ h₃ (fun _ hb ha => hap _ ha hb)
      (pathSufficient hB.2.1.1 (ambientPart hd hB))
      (minPath hA.2.1 hs (ambientPart hd hA)) (by omega) h₄
  have hs (A) (ha : component G (allV n) A) : card A≤2*d :=
    Nat.le_of_not_gt fun hi => h ⟨A,ha,hi⟩
  have := perm_total hf;rw [List.sum_append] at this
  obtain ⟨A,hA,-⟩ := componentProper G (S:=allV n) (by rw [cardAll];omega) hc
  obtain ⟨B,hB,hap⟩ := distinctPart hA hc
  obtain ⟨x,hx⟩ := hA.2.1.1
  obtain ⟨y,hy⟩ := hB.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  obtain ⟨P,hP,hx',hp⟩ := banPartPath hr hd hA hx h0 (hs _ hA) (i:=shade c (x,y)) hsub
  obtain ⟨Q,hQ,hy',hq⟩ := banPartPath hr hd hB hy h0 (hs _ hB) (i:=shade c (x,y)) hsub
  have hh := kpJoin (S:=unionV A B) (pathWiden (pathReverse hP) (fun _ hv => .inl hv))
    (pathWiden hQ (fun _ hv => .inr hv)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hap _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  have := ambientPart hd hA _ hx;have := ambientPart hd hB _ hy
  have := degree_lt_card G hx;have := degree_lt_card G hy
  exact stitchedPacking hR hf h₁ h₂ h₃ h₄ hn hA hB hap (by omega)
    (fun _ hC _ _ => afterBanPart hr hd hC (i:=shade c (x,y)) hsub)
    hh (by simp [cardAll,hp,hq];omega) (by simp [hp,hq];omega) (fun _ _ h => h)


end
end MixedForest
