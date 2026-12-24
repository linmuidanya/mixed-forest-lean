import MixedForest.FivePair

/-!
# Exact classification on all sufficiently large hosts

The induction attaches a full odd component to a previously solved list.
The one exceptional list of even components is [2]. In that case we first
prove the two-component bound at its original, nonasymptotic palette.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

variable {s : Nat}

theorem oddWithEdge (hs : 1 ≤ s) : IsMixed [2*s+1,2] := by
  refine ⟨?_,⟨2*s+1,by simp,by omega⟩,⟨2,by simp,by decide⟩⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem oddEdgePalette (hs : 1 ≤ s) (hn : 2*s+4 ≤ n) :
    mixedValue n [2*s+1,2] + 1 = pairTarget s n := by
  rw [mixedValue_general (.inr (by simp;omega))]
  have he : evenCount [2*s+1,2] = 1 := by simp only [evenCount];omega
  have hm : matchingBudget [2*s+1,2]-2 = s-1 := by simp only [matchingBudget];omega
  rw [he,hm]
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,or_true,ite_true,pairTarget]
  rw [show 2*s+1+2-2-1=2*s by omega]
  omega

theorem singleEdgeNonspanning (hs : 1 ≤ s) (hn : 2*s+4 ≤ n) :
    antiRamsey n [2*s+1,2] = mixedValue n [2*s+1,2] := by
  have hm := oddWithEdge hs
  have hn' : [2*s+1,2].sum ≤ n := by simp; omega
  by_cases hs' : s = 1
  · subst s
    exact twoBudget hm (by decide) hn'
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower n _ hm hn')
  intro c hc
  apply Nat.le_of_not_gt
  intro ht
  have hk : pairTarget s n ≤ UsesColors c := by
    rw [←oddEdgePalette hs hn]
    exact ht
  by_cases h2 : s = 2
  · subst s
    exact hc (fivePair hn hk)
  exact hc (solePairLarge (by omega) hn hk)

theorem oddEdgeTail (hs : 1 ≤ s) : TailBound [2*s+1,2] := by
  intro n hf
  rw [List.sum_cons,List.sum_cons,List.sum_nil,Nat.add_zero] at hf
  have hn := farStrict hf (by omega)
  have he : evenCount [2*s+1,2] = 1 := by simp only [evenCount];omega
  have hm : matchingBudget [2*s+1,2]-2=s-1 := by simp only [matchingBudget];omega
  rw [bonus,he,ite_eq_left rfl,hm]
  by_cases ha : s = 1
  · subst s
    have := shortPair (n:=n) (by omega)
    change antiRamsey n [3,2] < _ + 3
    omega
  have h1 := farCap (b:=s-1) (k:=2*s) hf (by omega) (by omega) (by omega) (by omega)
  have h2 := oddEdgePalette hs (n:=n) (by omega)
  rw [singleEdgeNonspanning hs (by omega)]
  unfold pairTarget at h2
  omega

theorem oneBudgetEven (hb : ∀ i ∈ J, 2 ≤ i)
    (he : 0 < evenCount J) (hm : matchingBudget J < 2) : J = [2] := by
  have hl := budget_length hb
  have ho := count_components J
  have hn := sum_eq_twice_budget_add_oddCount J
  cases J with
  | nil => simp [evenCount] at he
  | cons i t =>
    rw [List.length_cons] at hl ho
    have ht : t=[] := List.length_eq_zero_iff.mp (by omega)
    subst t
    rw [List.sum_cons,List.sum_nil] at hn
    rw [show i=2 by omega]

theorem tailAll (hb : ∀ i ∈ F, 2 ≤ i)
    (he : 0 < evenCount F) (hm : 2 ≤ matchingBudget F) : TailBound F := by
  generalize hq : oddCount F = q
  induction q generalizing F with
  | zero => exact evenTail hb hq hm
  | succ q ih =>
    obtain ⟨i,hi,ho⟩ := count_odd_pos.mp (show 0 < oddCount F by omega)
    have hp := List.perm_cons_erase hi
    obtain ⟨_,hq',he'⟩ := perm_parameters hp
    rw [oddCount,ho] at hq'
    rw [evenCount,ho] at he'
    let J := F.erase i
    have ht : ∀ j ∈ J, 2 ≤ j := fun _ hj =>
      hb _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hj))
    have hE : 0 < evenCount J := by unfold J;omega
    have hi' := hb _ hi
    apply tail_perm hp.symm
    by_cases hj : 2 ≤ matchingBudget J
    · have hp' := ih ht hE hj (by unfold J;omega)
      have ha := attachOdd (a:=i/2) (by omega) ht hE hj hp'
      rwa [show 2*(i/2)+1=i by omega] at ha
    have hj' := oneBudgetEven ht hE (by omega)
    change TailBound (i::J)
    rw [hj']
    have hh := oddEdgeTail (s:=i/2) (by omega)
    rwa [show 2*(i/2)+1=i by omega] at hh

/-- Large hosts, both even flags and any multiplicity of actual
edges and triples. The threshold is explicit. -/
theorem largeHostClassification (h : IsMixed F) (hf : 64*F.sum*F.sum ≤ n) :
    antiRamsey n F = mixedValue n F :=
  classifyTail h (tailAll h.1 (count_even_pos.mpr h.2.2) h.sizes.1) hf

end
end MixedForest
