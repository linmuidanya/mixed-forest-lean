import MixedForest.Basic
import EvenForest.Lower

/-! Parity counts and decompositions for the actual path model. In particular
the matching budget is witnessed by vertex-disjoint pattern edges, also for
odd components. The order relation below is non-induced containment. -/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}

theorem count_components (F : List Nat) :
    oddCount F + evenCount F = F.length := by
  induction F with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.length_cons, evenCount, oddCount]
    omega

theorem count_odd_pos : 0 < oddCount F ↔ ∃ k ∈ F, k % 2 = 1 := by
  induction F with
  | nil => simp [oddCount]
  | cons k ks ih =>
    simp only [oddCount, List.mem_cons]
    constructor
    · intro h
      by_cases hk : k % 2 = 1
      · exact ⟨k, .inl rfl, hk⟩
      obtain ⟨x,hx,he⟩ := ih.mp (by omega)
      exact ⟨x, .inr hx, he⟩
    · rintro ⟨x, rfl | hx, he⟩
      · omega
      have := ih.mpr ⟨x,hx,he⟩
      omega

theorem count_even_pos : 0 < evenCount F ↔ ∃ k ∈ F, k % 2 = 0 := by
  induction F with
  | nil => simp [evenCount]
  | cons k ks ih =>
    simp only [evenCount, List.mem_cons]
    constructor
    · intro h
      by_cases hk : k % 2 = 0
      · exact ⟨k, .inl rfl, hk⟩
      obtain ⟨x,hx,he⟩ := ih.mp (by omega)
      exact ⟨x, .inr hx, he⟩
    · rintro ⟨x, rfl | hx, he⟩
      · omega
      have := ih.mpr ⟨x,hx,he⟩
      omega

theorem budget_length (h : ∀ i ∈ F, 2 ≤ i) : F.length ≤ matchingBudget F := by
  induction F with
  | nil => simp
  | cons k ks ih =>
    have := h k (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [List.length_cons,matchingBudget]
    omega

theorem IsMixed.sizes (h : IsMixed F) :
    2 ≤ matchingBudget F ∧ 2 * matchingBudget F + 1 ≤ F.sum ∧
      5 ≤ F.sum ∧ 2 ≤ F.length := by
  have := count_odd_pos.mpr h.2.1
  have := count_even_pos.mpr h.2.2
  have := count_components F
  have := budget_length h.1
  have := sum_eq_twice_budget_add_oddCount F
  omega

theorem mixed_above_two (h : IsMixed F) (h2 : 2 ∉ F) : ∀ i ∈ F, 3 ≤ i := by
  intro i hi
  have := h.1 i hi
  have : i ≠ 2 := fun e => h2 (e ▸ hi)
  omega

theorem mixed_order_append (F J : List Nat) :
    matchingBudget (F ++ J) = matchingBudget F + matchingBudget J ∧
    oddCount (F ++ J) = oddCount F + oddCount J ∧
    evenCount (F ++ J) = evenCount F + evenCount J := by
  induction F with
  | nil => simp [matchingBudget,oddCount,evenCount]
  | cons k ks ih =>
    simp only [List.cons_append,matchingBudget,oddCount,evenCount]
    omega

theorem perm_parameters (h : F.Perm J) :
    matchingBudget F = matchingBudget J ∧ oddCount F = oddCount J ∧ evenCount F = evenCount J := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ ih => simp only [matchingBudget,oddCount,evenCount]; omega
  | swap => simp only [matchingBudget,oddCount,evenCount]; omega
  | trans _ _ h1 h2 => omega

theorem perm_total (h : F.Perm J) : F.sum = J.sum := by
  have := perm_parameters h
  have := sum_eq_twice_budget_add_oddCount F
  have := sum_eq_twice_budget_add_oddCount J
  omega

theorem perm_value (h : F.Perm J) (n : Nat) : mixedValue n F = mixedValue n J := by
  obtain ⟨hm,_,he⟩ := perm_parameters h
  have mem (a : Nat) : F.contains a = J.contains a := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,h.mem_iff]
  simp only [mixedValue,perm_total h,hm,he,mem]

theorem perm_contained (h : F.Perm J) : contained F J := by
  intro n ps hp
  exact permCopy h.symm ⟨ps,hp,fun _ he => he⟩

theorem perm_ar (h : F.Perm J) (hn : F.sum ≤ n) : antiRamsey n F = antiRamsey n J :=
  Nat.le_antisymm (monotoneAR (perm_contained h) (perm_total h ▸ hn))
    (monotoneAR (perm_contained h.symm) hn)

theorem cut_one (F : List Nat) : contained F [F.sum] := by
  intro N ps hp
  obtain ⟨p,rfl,hp'⟩ := List.map_eq_singleton_iff.mp hp.1
  obtain ⟨qs,hq,hf,hg⟩ := cutPath F p hp'
  exact ⟨qs,⟨hq,by simpa [hf] using hp.2⟩, fun e he =>
    List.mem_flatMap.mpr ⟨p,by simp,hg e he⟩⟩

/-- Take alternate edges in every component, dropping its last vertex if its order is odd. -/
theorem matchingPieces (ps : List (WalkList n)) :
    ∃ qs : List (WalkList n), qs.map List.length = matching (matchingBudget (ps.map List.length)) ∧
      qs.flatten.Sublist ps.flatten ∧
      ∀ e ∈ qs.flatMap pathEdges, e ∈ ps.flatMap pathEdges := by
  induction ps with
  | nil => exact ⟨[],rfl,.slnil,by simp⟩
  | cons p ps ih =>
    obtain ⟨qs,hq,hf,hg⟩ := ih
    let l := 2*(p.length/2)
    obtain ⟨rs,hr,hfr,her⟩ := cutPath (matching (p.length/2)) (p.take l)
      (by rw [List.length_take,matchingSum]; unfold l;omega)
    refine ⟨rs ++ qs,?_,?_,?_⟩
    · rw [List.map_append,hr,hq,List.map_cons,matchingBudget,matchingAdd]
    · rw [List.flatten_append,hfr,List.flatten_cons]
      exact List.Sublist.append (List.take_sublist l p) hf
    intro e he
    rw [List.flatMap_append] at he
    rw [List.flatMap_cons]
    rcases List.mem_append.mp he with h|h
    · have hh := pathAppend (p.take l) (p.drop l) e (List.mem_append_left _ (her e h))
      exact List.mem_append_left _ (by simpa using hh)
    exact List.mem_append_right _ (hg e h)

theorem matchingContained (F : List Nat) : contained (matching (matchingBudget F)) F := by
  intro N ps hp
  obtain ⟨qs,hq,hf,hg⟩ := matchingPieces ps
  rw [hp.1] at hq
  exact ⟨qs,⟨hq,List.Nodup.sublist hf hp.2⟩,hg⟩

theorem cliqueLowerMixed (h : IsMixed F) (hn : F.sum ≤ n) :
    chooseTwo (F.sum - 2 - (if F.contains 2 then 1 else 0)) + 1 ≤ antiRamsey n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (F.sum - 2 - (if F.contains 2 then 1 else 0)) (by omega)
  have := h.sizes
  rw [← hS, ← cliquePalette (by omega : card S + 2 ≤ n)]
  apply arWitness
  by_cases h2 : 2 ∈ F
  · simp [h2] at hS
    exact cliqueAvoid S 2 (.inl rfl) h.1 (by omega)
  simp [h2] at hS
  exact cliqueAvoid S 3 (.inr rfl) (mixed_above_two h h2) (by omega)

end
end MixedForest
