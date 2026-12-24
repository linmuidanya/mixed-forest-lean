import MixedForest.PairPrice

/-! # An all-host transfer above the lower triple thresholds -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem matchedOrders (h : ∀ i∈F, 2≤i) :
    F.length≤matchingBudget F ∧ (F.length=matchingBudget F → ∀ i∈F, i≤3) := by
  induction F with
  | nil => simp [matchingBudget]
  | cons a F ih =>
    have ha := h a (by simp)
    obtain ⟨he,he'⟩ := ih (fun i hi => h _ (by simp [hi]))
    simp only [List.length_cons,matchingBudget]
    refine ⟨by omega,fun hb i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact he' (by omega) i hi

theorem pairRestore (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : (3::J).sum≤n)
    (hr : 4 ≤ oddCount J ∨ 12 ≤ matchingBudget J ∨
      oddCount J=2 ∧ 9≤matchingBudget J ∨ oddCount J=3 ∧ 11≤matchingBudget J) :
    antiRamsey n (3::J)=mixedValue n (3::J) := by
  by_cases h₀ : (3::J).sum=n
  · subst n;exact spanningClassification (prependTriple hj)
  by_cases hf : ∀ i∈3::J, i≤3
  · exact shortClassification (prependTriple hj) hf hn
  have hl := matchedOrders hj.1
  have hl' : J.length < matchingBudget J := Nat.lt_of_le_of_ne hl.1
    (fun he => hf fun i hi => (List.mem_cons.mp hi).elim (fun h => Nat.le_of_eq h) (hl.2 he i))
  have he := count_even_pos.mpr hj.2.2
  have ho := count_odd_pos.mpr hj.2.1
  have ht := count_components J
  have hc := sum_eq_twice_budget_add_oddCount J
  let b := matchingBudget J-1
  let q := oddCount J + 1
  let d := (J.sum+3)/2
  have hk : J.sum=2*b+q+1 := by unfold b q;omega
  have hu : 2*d ≤ J.sum+3 := by unfold d;omega
  have hu' : J.sum+3≤2*d+1 := by unfold d;omega
  have hq : q≤b := by unfold b q;omega
  have hq' : 2≤q := by unfold q;omega
  have hr' : 5≤q ∨ 11≤b ∨ q=3 ∧ 8≤b ∨ q=4 ∧ 10≤b := by unfold b q;omega
  have hη : bonus J≤1 := by unfold bonus;split <;> omega
  obtain ⟨h1,h3⟩ := pairBounds hk hu hu' hq hq' hη hr'
  have hn' : J.sum+3<n := by simp only [List.sum_cons] at h₀ hn;omega
  exact pairRestoreBound hj h2 hh hn' (by unfold b;omega : matchingBudget J=b+1)
    (by omega) (by omega) (by omega : 6≤d) hu hu' h1 h3

/-- A first application needs only the fully proved one-odd predecessor. -/
theorem twoOddTriple (h : IsMixed F) (h2 : 2∈F) (h3 : 3∈F)
    (hq : oddCount F=2) (hb : 13≤matchingBudget F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  have hp := List.perm_cons_erase h3
  let J := F.erase 3
  obtain ⟨hu,ho,he⟩ := perm_parameters hp
  rw [matchingBudget] at hu
  rw [oddCount] at ho
  have h2' : 2∈J := (List.mem_cons.mp (hp.mem_iff.mp h2)).resolve_left (by decide)
  have hj : IsMixed J :=
    ⟨fun i hi => h.1 _ (hp.mem_iff.mpr (List.mem_cons.mpr (.inr hi))),
      count_odd_pos.mp (by unfold J;omega),⟨2,h2',by decide⟩⟩
  rw [perm_ar hp hn,perm_value hp]
  exact pairRestore hj h2' (fun _ hh _ => oneOddWithPair hj (by omega) h2' hh)
    (by rwa [←perm_total hp]) (.inr (.inl (by omega)))

end
end MixedForest
