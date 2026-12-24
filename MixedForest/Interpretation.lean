import MixedForest.Main

/-!
# Interpreting the parameters in the complete-graph model

In each listed realization we take alternate edges for the lower bound on
the matching number and every second vertex for a cover of the same size.
This also checks the matching-number interpretation when the pattern has
repeated component orders. No mixed-forest result is needed for this step.
-/

namespace MixedForest
open EvenForest EvenForest.CycleBound
variable {n m : Nat} {F : List Nat} {P : WalkList n} {ps qs : List (WalkList n)}

/-- Second, fourth, and subsequent even positions, with positions counted from one. -/
def alternateCover : WalkList n → WalkList n
  | _ :: y :: p => y :: alternateCover p
  | _ => []

theorem alternateCover_length (p : WalkList n) :
    (alternateCover p).length = p.length / 2 := by
  match p with
  | [] | [_] => simp [alternateCover]
  | _ :: y :: t =>
    simp only [alternateCover,List.length_cons,alternateCover_length t]
    omega

theorem alternateCover_hits (p : WalkList n) {e : Edge n} (he : e ∈ pathEdges p) :
    ∃ v ∈ alternateCover p, incident e v := by
  match p with
  | [] => simp [pathEdges] at he
  | [_] => simp [pathEdges] at he
  | x :: y :: t =>
    rw [pathEdges] at he
    rw [alternateCover]
    rcases List.mem_append.mp he with h | h
    · exact ⟨y, List.mem_cons_self, (pairEnds h).2.1⟩
    match t with
    | [] => simp [pathEdges] at h
    | z :: t =>
      rw [pathEdges] at h
      rcases List.mem_append.mp h with h | h
      · exact ⟨y, List.mem_cons_self, (pairEnds h).1⟩
      obtain ⟨v, hv, ha⟩ := alternateCover_hits (z :: t) h
      exact ⟨v, List.mem_cons_of_mem _ hv, ha⟩

theorem coverLength (ps : List (WalkList n)) :
    (ps.flatMap alternateCover).length = matchingBudget (ps.map List.length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.length_append,alternateCover_length,ih,
      List.map_cons,matchingBudget]

theorem coverCount {vs : WalkList n} (qs : List (WalkList n))
    (hv : ∀ q ∈ qs, ∃ v ∈ q, v ∈ vs) :
    qs.length ≤ (qs.flatten.filter (fun v => v ∈ vs)).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨v,hv',hvs⟩ := hv q (by simp)
    have hu : 0 < (q.filter (fun u => u ∈ vs)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hv',decide_eq_true hvs⟩)
    have := ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))
    rw [List.length_cons,List.flatten_cons,List.filter_append,List.length_append]
    omega

/-- Every matching contained in the edges of the realization has at most
the stated size, even when some component orders agree. -/
theorem matchingSizeBound (hp : IsCopy F ps) (hm : IsCopy (matching m) qs)
    (he : ∀ e ∈ qs.flatMap pathEdges, e ∈ ps.flatMap pathEdges) :
    m ≤ matchingBudget F := by
  have hh (q) (hq : q ∈ qs) : ∃ v ∈ q, v ∈ ps.flatMap alternateCover := by
    have hq₂ : q.length = 2 := by
      have h' := List.mem_map_of_mem (f := List.length) hq
      rw [hm.1] at h'
      exact (List.mem_replicate.mp h').2
    have hd := (List.pairwise_flatten.mp hm.2).1 q hq
    obtain ⟨x,y,rfl⟩ : ∃ x y, q = [x,y] := by
      match q with
      | [] | [_] => simp at hq₂
      | x :: y :: t =>
        have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hq₂;omega)
        exact ⟨x,y,by rw [ht]⟩
    obtain ⟨e,hed⟩ := getEdge (show x ≠ y by simpa using hd)
    have hh : e ∈ pathEdges [x,y] := by simpa [pathEdges] using hed
    obtain ⟨p,hp',he'⟩ := List.mem_flatMap.mp (he e (List.mem_flatMap.mpr ⟨_,hq,hh⟩))
    obtain ⟨v,hv,hi⟩ := alternateCover_hits p he'
    exact ⟨v,pathEnds hh _ hi,List.mem_flatMap.mpr ⟨p,hp',hv⟩⟩
  have h₁ := coverCount qs hh
  have h₂ := lenSubset (List.Nodup.sublist List.filter_sublist hm.2)
    (l := qs.flatten.filter (fun v => v ∈ ps.flatMap alternateCover))
    (r := ps.flatMap alternateCover)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have h₃ : qs.length = m := by simpa [matching] using congrArg List.length hm.1
  rw [coverLength,hp.1] at h₂
  omega

theorem matchingNumber_realized (hp : IsCopy F ps) :
    copyIn (onEdges (ps.flatMap pathEdges)) (matching (matchingBudget F)) ∧
    ∀ m, copyIn (onEdges (ps.flatMap pathEdges)) (matching m) → m ≤ matchingBudget F := by
  refine ⟨matchingContained F n ps hp,?_⟩
  rintro m ⟨qs,hm,he⟩
  exact matchingSizeBound hp hm he

theorem matchingNumber (F : List Nat) :
    contained (matching (matchingBudget F)) F ∧
      ∀ m, contained (matching m) F → m ≤ matchingBudget F := by
  obtain ⟨ps,ho,hv,_⟩ := cutPath F (List.finRange F.sum) List.length_finRange
  have hp : IsCopy F ps := ⟨ho,by rw [hv];exact List.nodup_finRange _⟩
  exact ⟨matchingContained F,fun m hm => (matchingNumber_realized hp).2 m (hm _ ps hp)⟩


theorem matchingBudget_sum (orders : List Nat) :
    matchingBudget orders = (orders.map (fun v => v / 2)).sum := by
  induction orders with
  | nil => rfl
  | cons k ks ih => simp [matchingBudget,ih]

theorem evenCount_filter (orders : List Nat) :
    evenCount orders = (orders.filter (fun v => v % 2 == 0)).length := by
  induction orders with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : k % 2 = 0
    · simp [evenCount,hk,ih,Nat.add_comm]
    have hk' : k % 2 = 1 := by omega
    simp [evenCount,hk',ih]

theorem splitValue_edges (S : VSet n) : splitValue n (card S) = size (meets S) := by
  have := meetingCount S
  unfold splitValue
  omega

theorem splitValue_difference (b : Nat) (hb : b ≤ n) :
    splitValue n b = chooseTwo n - chooseTwo (n - b) := by
  obtain ⟨S,hS⟩ := getSet (n := n) b hb
  have h := splitSize (complete n) (meets S) (endsIn (outside S))
    (by simp only [complete,meets,endsIn,outside];grind)
    (by simp only [meets,endsIn,outside];grind)
  rw [completeCount,cliqueCount,←splitValue_edges,hS] at h
  have ho := cardOutside S
  rw [show n - b = card (outside S) by omega]
  omega

/-- The classification with the forest assumptions and the value written out.
Here the linear count uses the difference of two clique sizes. -/
theorem manuscript_classification (n : Nat) (F : List Nat)
    (hs : ∀ k ∈ F, 2 ≤ k) (ho : ∃ k ∈ F, k % 2 = 1)
    (he : ∃ k ∈ F, k % 2 = 0) (hn : F.sum ≤ n) :
    let b := (F.map (fun k => k / 2)).sum - 2
    let δ := if 2 ∈ F then 1 else 0
    let η := if (F.filter (fun k => k % 2 == 0)).length = 1 then 1 else 0
    EvenForest.antiRamsey n F =
      if 2 ∈ F ∧ n = F.sum then
        chooseTwo (F.sum - 3) + 1 + (if 3 ∈ F then 0 else 1)
      else
        max (chooseTwo (F.sum - 2 - δ) + 1)
          (chooseTwo n - chooseTwo (n - b) + 1 + η) := by
  have h : IsMixed F := ⟨hs,ho,he⟩
  have hb : matchingBudget F - 2 ≤ n := by
    have := sum_eq_twice_budget_add_oddCount F
    omega
  rw [← matchingBudget_sum, ← evenCount_filter]
  dsimp only
  rw [← splitValue_difference _ hb, antiRamsey_mixed n F h hn]
  simp only [mixedValue,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]

end MixedForest
