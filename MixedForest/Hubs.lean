import MixedForest.Patterns
import EvenForest.PathBase

/-! The two linear lower bounds in §1.2. The two exterior colors for a unique
even component are the actual coloring of EvenForest.PathBase. The estimate
`forestBudget` accounts for all components together. -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}

theorem linearSplit (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    L m n = splitValue n (m-2) + 1 := by
  obtain ⟨T,hT⟩ := getSet (n := n) (m-2) (by omega)
  have ht := meetingCount T
  rw [hT, show m-2+1=m-1 by omega] at ht
  unfold L splitValue
  rw [show m-2+1=m-1 by omega]
  omega

theorem oneColorLower (h : IsMixed F) (hn : F.sum ≤ n) :
    splitValue n (matchingBudget F - 2) + 1 ≤ antiRamsey n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (matchingBudget F-2) (by have := h.sizes; omega)
  obtain ⟨e,he⟩ := outsidePair (S := S) (by have := h.sizes; omega)
  have hs : avoids (linearColor S) F :=
    fun hr => matchingAvoid (S := S) (by have := h.sizes; omega)
      (rainbowContain (matchingContained F) hr)
  have hc := arWitness hs
  rw [patternPalette (c := linearColor S) (G := meets S) (fun _ => rfl)
    ⟨e,fun hh => hh.elim he.1 he.2⟩] at hc
  have hm := meetingCount S
  rw [hS] at hm
  unfold splitValue
  omega

theorem forestBudget (S : VSet n) (f : Edge n) (ps : List (WalkList n))
    (hd : ps.flatten.Nodup) :
    ps.flatten.length ≤ 2 * hits S ps.flatten +
      lowCount ((ps.flatMap pathEdges).map (pathColor S f)) + ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    have hp := pathBudget S f p hd.1
    have ht := ih hd.2.1
    rw [List.flatten_cons,List.length_append,hitsAppend,List.length_cons,List.flatMap_cons,
      List.map_append]
    unfold lowCount at *
    rw [List.filter_append,List.length_append]
    omega

theorem twoColorAvoid (h : IsMixed F) (he : evenCount F = 1)
    (hS : card S = matchingBudget F - 2) (f : Edge n) :
    avoids (pathColor S f) F := by
  rintro ⟨ps,⟨hl,hd⟩,hr⟩
  have hv := forestBudget S f ps hd
  have hlow : lowCount ((ps.flatMap pathEdges).map (pathColor S f)) ≤ 2 :=
    lenSubset (List.Nodup.sublist List.filter_sublist hr) (r := List.range 2)
      fun _ hi => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  have := hitsBound hd S
  have := h.sizes
  have := count_components F
  have := sum_eq_twice_budget_add_oddCount F
  have hlen : ps.length = F.length := by rw [← hl,List.length_map]
  rw [List.length_flatten,hl] at hv
  omega

/-- This includes the budget two case, where there are no hubs. -/
theorem twoColorLower (h : IsMixed F) (hn : F.sum ≤ n) (he : evenCount F = 1) :
    splitValue n (matchingBudget F - 2) + 1 + 1 ≤ antiRamsey n F := by
  have hs := h.sizes
  obtain ⟨S,hS⟩ := getSet (n := n) (matchingBudget F-2) (by omega)
  obtain ⟨f,hf⟩ := outsidePair (S := S) (by omega)
  have ha := arWitness (twoColorAvoid h he hS f)
  by_cases hm : 3 ≤ matchingBudget F
  · rwa [pathPalette hm (by omega) hS hf, linearSplit (by omega) (by omega)] at ha
  have hm' : matchingBudget F = 2 := by omega
  rw [hm']
  simp only [show splitValue n (2-2) = 0 by simp [splitValue], Nat.zero_add]
  apply Nat.le_trans _ ha
  let T : VSet n := fun v => v = f.val.1 ∨ S v
  have ht : card T ≤ card S+1 :=
    lenSubset (distinctVertices T) (r := f.val.1 :: vertices S) fun x hx =>
      List.mem_cons.mpr ((vertexMem.mp hx).imp_right vertexMem.mpr)
  obtain ⟨g,hg⟩ := outsidePair (S := T) (by omega)
  have hgf : g ≠ f := by intro heq; subst g; exact hg.1 (.inl rfl)
  have hg' : ¬ meets S g := fun a => a.elim (fun h => hg.1 (.inr h)) (fun h => hg.2 (.inr h))
  have hf' : ¬ meets S f := fun a => a.elim hf.1 hf.2
  rw [← paletteSize]
  apply lenSubset (l := [0,1]) (by decide)
  intro i hi
  rw [memColors]
  rcases List.mem_cons.mp hi with rfl|hi
  · exact ⟨g,trivial,by simp [pathColor,hg',hgf]⟩
  obtain rfl := List.mem_singleton.mp hi
  exact ⟨f,trivial,by simp [pathColor,hf']⟩

theorem hubLowerMixed (h : IsMixed F) (hn : F.sum ≤ n) :
    splitValue n (matchingBudget F - 2) + 1 + (if evenCount F = 1 then 1 else 0)
      ≤ antiRamsey n F := by
  split
  · exact twoColorLower h hn (by assumption)
  exact oneColorLower h hn

end
end MixedForest
