import MixedForest.TinyFold

/-! # Grouping the remaining even components without changing the palette -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem cutGroupsLists (blocks : List (List Nat)) (ps : List (WalkList n))
    (he : ps.map List.length = blocks.map List.sum) :
    ∃ qs : List (WalkList n), qs.map List.length = blocks.flatten ∧
      qs.flatten = ps.flatten ∧
      ∀ e ∈ qs.flatMap pathEdges, e ∈ ps.flatMap pathEdges := by
  induction blocks generalizing ps with
  | nil =>
    simp at he
    subst ps
    exact ⟨[],rfl,rfl,fun _ h => h⟩
  | cons U V ih =>
    obtain ⟨p,t,rfl,hl,ht⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨P,hP,fP,eP⟩ := cutPath U p hl
    obtain ⟨Q,hQ,fQ,eQ⟩ := ih t ht
    refine ⟨P++Q,by simp [hP,hQ],by simp [fP,fQ],?_⟩
    intro e h
    simp only [List.flatMap_append,List.flatMap_cons,List.mem_append] at h ⊢
    exact h.imp (eP e) (eQ e)

theorem cutGroups (blocks : List (List Nat)) (h : F.Perm blocks.flatten) :
    contained F (blocks.map List.sum) := by
  intro N ps hc
  obtain ⟨qs,hq,hf,he⟩ := cutGroupsLists blocks ps hc.1
  exact permCopy h.symm ⟨qs,⟨hq,hf ▸ hc.2⟩,fun _ h' => he _ h'⟩

theorem actualEdgePerm (h : IsMixed F) (h2 : 2 ∈ F) :
    ∃ i J, 1 ≤ i ∧ F.Perm (2::(2*i+1)::J) ∧ (∀ j ∈ J, 2 ≤ j) := by
  obtain ⟨a,ha,ho⟩ := h.2.1
  have hh := h.1 a ha
  have hp := List.perm_cons_erase h2
  have hi : a ∈ F.erase 2 := (List.mem_cons.mp (hp.mem_iff.mp ha)).resolve_left (by omega)
  have he := hp.trans ((List.perm_cons_erase hi).cons 2)
  refine ⟨a/2,(F.erase 2).erase a,by omega,?_,fun j hj => h.1 j (he.mem_iff.mpr (by simp [hj]))⟩
  rwa [show 2*(a/2)+1=a by omega]

theorem oddPairGroupFirst (h : IsMixed F) (hn : F.sum < n)
    (hp : F.Perm (2::(2*i+1)::J)) (hi : 1 ≤ i)
    (hq : oddCount F=1) (hj : ∀ j ∈ J, 2 ≤ j) :
    antiRamsey n F = mixedValue n F := by
  by_cases hem : J=[]
  · subst J
    have he : F.Perm [2*i+1,2] := hp.trans (.swap ..)
    have hx := perm_total he
    simp at hx
    rw [perm_ar he (by omega),perm_value he,singleEdgeNonspanning hi (by omega)]
  have hparam := perm_parameters hp
  simp only [matchingBudget,oddCount,evenCount] at hparam
  have hj' := budget_length hj
  have ht := List.length_pos_iff.mpr hem
  have he : 2 ≤ evenCount F := by have := count_components J;omega
  have hsum : J.sum = 2*matchingBudget J := by
    have := sum_eq_twice_budget_add_oddCount J
    omega
  have hbudget : matchingBudget F-2=i+matchingBudget J-1 := by omega
  have hF : F.sum=2*(i+matchingBudget J)+3 := by
    have hh := perm_total hp
    simp only [List.sum_cons] at hh
    omega
  have h2 : F.contains 2 = true := List.contains_iff_mem.mpr (hp.mem_iff.mpr (by simp))
  have hv : mixedValue n F + 1 = twoTarget (i+matchingBudget J) n := by
    rw [mixedValue_general (.inr hn),hF,hbudget,h2,
      ite_eq_left rfl, ite_eq_right (show evenCount F ≠ 1 by omega),
      show 2*(i+matchingBudget J)+3-2-1=2*(i+matchingBudget J) by omega,twoTarget]
    omega
  have hc : contained F [2*i+1,2*matchingBudget J,2] := by
    have hP : F.Perm (((2*i+1)::J)++[2]) :=
      hp.trans (List.perm_append_comm (l₁:=[2]) (l₂:=(2*i+1)::J))
    have hs := cutGroups [[2*i+1],J,[2]] (F:=F) (by simpa using hP)
    simpa [hsum] using hs
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower n _ h (by omega))
  intro c hno
  exact Nat.le_of_not_gt fun ht' =>
    hno (rainbowContain hc (groupedOneOdd hi (by omega) rfl (by omega) (by omega)))

/-- All hosts for one odd component and at least one actual edge.
The list can contain arbitrarily many further even components, even further edges. -/
theorem oneOddWithPair (h : IsMixed F) (hq : oddCount F=1)
    (h2 : 2 ∈ F) (hn : F.sum ≤ n) :
    antiRamsey n F = mixedValue n F := by
  by_cases hsp : n = F.sum
  · subst n
    exact spanningClassification h
  obtain ⟨i,J,hi,hp,hj⟩ := actualEdgePerm h h2
  exact oddPairGroupFirst h (by omega) hp hi hq hj

end
end MixedForest
