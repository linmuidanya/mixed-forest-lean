import MixedForest.Interpretation

/-!
# One-edge deletions of a mixed linear forest

Duo-Lei Wang, *Anti-Ramsey Numbers of Mixed Linear Forests*, the corollary
following Theorem 1.1. The clique and split constructions are credited to
Fang, Győri, Lu and Xiao (Proposition 1) and Xie and Yuan (Figure 1 and
Theorem 1.7). We obtain the forbidden-subgraph witnesses directly from the
private colors in the corresponding anti-Ramsey constructions.
-/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {G : Graph n} {c : Coloring n}

/-- A copy of one of the single-edge deletions of F. Keeping the full
vertex lists in IsCopy retains any vertices isolated by the deletion.
The host may contain the omitted edge too. -/
def HasEdgeDeletion (G : Graph n) (F : List Nat) : Prop :=
  ∃ ps, IsCopy F ps ∧ ∃ f ∈ ps.flatMap pathEdges,
    ∀ e ∈ ps.flatMap pathEdges, e ≠ f → G e

/-- Maximum size of a graph on n vertices avoiding all the deletions of F. -/
def deletionTuran (n : Nat) (F : List Nat) : Nat :=
  (List.range (chooseTwo n + 1)).foldl (fun best j =>
    if ∃ G : Graph n, size G = j ∧ ¬ HasEdgeDeletion G F then max best j else best) 0

theorem deletionTuran_le_iff {q : Nat} :
    deletionTuran n F ≤ q ↔ ∀ G : Graph n, ¬ HasEdgeDeletion G F → size G ≤ q := by
  unfold deletionTuran
  rw [scanBound]
  constructor
  · intro h G hg
    have ht : size G ≤ size (complete n) := sizeMono (fun _ _ => trivial)
    rw [completeCount] at ht
    exact h.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le ht)) ⟨G,rfl,hg⟩
  · intro h
    exact ⟨Nat.zero_le _,fun _ _ ⟨G,hg,hf⟩ => hg ▸ h G hf⟩

theorem deletionWitness (hg : ¬ HasEdgeDeletion G F) :
    size G ≤ deletionTuran n F :=
  deletionTuran_le_iff.mp (Nat.le_refl _) G hg

theorem mixedCopyEdge (h : IsMixed F) {ps : List (WalkList n)} (hp : IsCopy F ps) :
    ∃ e, e ∈ ps.flatMap pathEdges := by
  obtain ⟨k,hk,_⟩ := h.2.1
  have hl := h.1 k hk
  rw [←hp.1] at hk
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hk
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (l := p) (by omega)
  obtain ⟨e,he,_⟩ := path_incident p ((List.pairwise_flatten.mp hp.2).1 _ hm) hl v hv
  exact ⟨e,List.mem_flatMap.mpr ⟨_,hm,he⟩⟩

/-- A rainbow copy for a coloring constant off G has at most one edge off G. -/
theorem deletionOfRainbow (h : IsMixed F) (hx : ∀ e f, ¬ G e → ¬ G f → c e = c f)
    (hr : HasRainbowCopy c F) : HasEdgeDeletion G F := by
  obtain ⟨ps,hp,hd⟩ := hr
  refine ⟨ps,hp,?_⟩
  by_cases hmiss : ∃ f ∈ ps.flatMap pathEdges, ¬ G f
  · obtain ⟨f,hf,hg⟩ := hmiss
    refine ⟨f,hf,fun e he hne => ?_⟩
    exact Classical.byContradiction fun hbad => hne (injectList hd he hf (hx e f hbad hg))
  obtain ⟨f,hf⟩ := mixedCopyEdge h hp
  exact ⟨f,hf,fun e he _ => Classical.byContradiction fun hg => hmiss ⟨e,he,hg⟩⟩

/-- When the color of each edge in G occurs only once in the host, a copy of
any deletion extends to a rainbow copy by using the deleted host edge. -/
theorem freeOfPrivateColors (ha : avoids c F)
    (hi : ∀ e f, G e → c e = c f → e = f) : ¬ HasEdgeDeletion G F := by
  rintro ⟨ps,hp,g,hg,hs⟩
  refine ha ⟨ps,hp,mappedDistinct (copyDistinct hp.2) ?_⟩
  intro e he f hf h
  by_cases h₁ : e = g
  · by_cases h₂ : f = g
    · exact h₁.trans h₂.symm
    exact (hi f e (hs f hf h₂) h.symm).symm
  exact hi e f (hs e he h₁) h

theorem deletionUpper (h : IsMixed F) (hn : F.sum ≤ n) :
    deletionTuran n F ≤ antiRamsey n F - 1 := by
  apply deletionTuran_le_iff.mpr
  intro G hg
  let c : Coloring n := fun e => if G e then edgeCode e else 0
  have hzero : ∃ f, ¬ G f := by
    apply Classical.byContradiction
    intro hall
    obtain ⟨ps,hq,hv,_⟩ := cutPath F ((List.finRange n).take F.sum) (by simp [hn])
    have hp : IsCopy F ps := ⟨hq, by rw [hv];exact (List.nodup_finRange _).take⟩
    obtain ⟨e,he⟩ := mixedCopyEdge h hp
    exact hg ⟨ps,hp,e,he,fun f _ _ => Classical.byContradiction fun h' => hall ⟨f,h'⟩⟩
  have ha : avoids c F := fun hr => hg (deletionOfRainbow h
    (fun e f he hf => by simp [c,he,hf]) hr)
  have := arWitness ha
  rw [patternPalette (G := G) (fun _ => rfl) hzero] at this
  omega

private theorem codeHigh (e : Edge n) : 2 ≤ edgeCode e := by unfold edgeCode; omega

theorem deletionClique (h : IsMixed F) (hn : F.sum ≤ n) :
    chooseTwo (F.sum - 2 - (if F.contains 2 then 1 else 0)) ≤ deletionTuran n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (F.sum - 2 - (if F.contains 2 then 1 else 0)) (by omega)
  rw [←hS, ←cliqueCount S]
  have hmin := h.sizes
  have ha : avoids (cliqueColor S) F := by
    by_cases h₂ : 2 ∈ F
    · simp [h₂] at hS
      exact cliqueAvoid S 2 (.inl rfl) h.1 (by omega)
    simp [h₂] at hS
    exact cliqueAvoid S 3 (.inr rfl) (mixed_above_two h h₂) (by omega)
  refine deletionWitness (freeOfPrivateColors ha ?_)
  intro e f he heq
  by_cases hf : endsIn S f
  · exact edgeCodeInj (by simpa [cliqueColor, he, hf] using heq)
  simp only [cliqueColor, ite_eq_left he, ite_eq_right hf] at heq
  have := codeHigh e
  omega

theorem singletonSize (e : Edge n) : size (fun f => f = e) = 1 := by
  have hm : ∀ f, f ∈ edges (fun f => f = e) ↔ f ∈ [e] := by simp
  exact lenAgree (edgeListNodup _) (show [e].Nodup by simp) hm

theorem deletionSplit (h : IsMixed F) (hn : F.sum ≤ n) :
    splitValue n (matchingBudget F - 2) + (if evenCount F = 1 then 1 else 0)
      ≤ deletionTuran n F := by
  have hh := h.sizes
  obtain ⟨S,hS⟩ := getSet (n := n) (matchingBudget F-2) (by omega)
  rw [←hS, splitValue_edges]
  split
  · rename_i hone
    obtain ⟨g,hg⟩ := outsidePair (S := S) (by omega)
    have hn' : ¬ meets S g := fun ht => ht.elim hg.1 hg.2
    let G : Graph n := fun f => meets S f ∨ f = g
    have hs : size G = size (meets S) + 1 := by
      rw [splitSize G (meets S) (fun f => f = g) (fun _ => Iff.rfl)
        (fun f hf hfg => hn' (hfg ▸ hf)), singletonSize]
    rw [←hs]
    refine deletionWitness (freeOfPrivateColors (twoColorAvoid h hone hS g) ?_)
    intro e f he heq
    have := codeHigh e
    have := codeHigh f
    simp only [pathColor] at heq
    unfold G at he
    have hi := @edgeCodeInj n e f
    grind
  rw [Nat.add_zero]
  have ha : avoids (linearColor S) F :=
    fun hr => matchingAvoid (S := S) (by omega) (rainbowContain (matchingContained F) hr)
  refine deletionWitness (freeOfPrivateColors ha ?_)
  intro e f he heq
  by_cases hf : meets S f
  · exact edgeCodeInj (by simpa [linearColor,he,hf] using heq)
  simp only [linearColor, ite_eq_left he, ite_eq_right hf] at heq
  have := codeHigh e
  omega

/-- The one-edge-deletion corollary. The separate spanning value for a
literal edge is not used at the endpoint N + δ. -/
theorem deletionTuran_mixed (n : Nat) (F : List Nat) (h : IsMixed F)
    (hn : F.sum + (if 2 ∈ F then 1 else 0) ≤ n) :
    deletionTuran n F = antiRamsey n F - 1 := by
  have hN : F.sum ≤ n := by omega
  apply Nat.le_antisymm (deletionUpper h hN)
  have hδ : 2 ∉ F ∨ F.sum < n := by split at hn <;> grind
  have := deletionClique h hN
  have := deletionSplit h hN
  rw [antiRamsey_mixed n F h hN, mixedValue_general hδ]
  omega

end
end MixedForest
