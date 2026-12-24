import MixedForest.ReducedPrice

/-! # Restoration with at least three predecessor odd components -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

theorem restorePriceBand (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : (3::J).sum≤n)
    (hr : oddCount J=1 ∧ 8≤matchingBudget J ∨
      oddCount J=2 ∧ 6≤matchingBudget J ∨ oddCount J=3 ∧ 5≤matchingBudget J) :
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
  have hr' : q=2 ∧ 7≤b ∨ q=3 ∧ 5≤b ∨ q=4 ∧ 4≤b := by unfold b q;omega
  have hη : bonus J≤1 := by unfold bonus;split <;> omega
  have hη' : q=b → bonus J=1 := by
    intro hh
    have : evenCount J=1 := by unfold b q at hh;omega
    simp [bonus,this]
  have hn' : J.sum+3<n := by simp only [List.sum_cons] at h₀ hn;omega
  have hb' : matchingBudget J=b+1 := by unfold b;omega
  obtain ⟨hc,hl⟩ := pairValueCost h2 hb' (Nat.le_refl (mixedValue n (3::J)+1)) hn'
  obtain ⟨hw,hx⟩ := reducedCeiling hk hu (by omega) hr' hη' hc hl
  obtain ⟨ha,hz⟩ := reducedHorizon hk hu hu' hη hr'
  by_cases hi : splitValue n b+2+bonus J+(J.sum+2*d) ≤ mixedValue n (3::J)+1+(n+2*b-3)
  · exact pairRestoreAt hj h2 hh hn' hb' (by omega) (by omega) (by omega) hu hu' (by omega) hi
  have hn₁ : J.sum+6≤n := by
    apply Nat.le_of_not_gt;intro h
    have := splitAdvance (b:=b) (m:=n) (n:=J.sum+5) (by omega) (by omega)
    have := Nat.le_mul_of_pos_left (J.sum+5-n) (show 1≤b by omega)
    omega
  have hn₂ : n≤J.sum+10 := by omega
  exact reducedRestoreAt hj h2 hh hn' hb' (by omega) (by omega) (by omega) (by omega) hn₁ hn₂
    hu hu' (by omega) (tripleBudget (by omega) (by omega) (by omega) ha hc hl) hx

theorem restoreWithPair (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : (3::J).sum≤n)
    (hr : 3 ≤ oddCount J ∨ 8 ≤ matchingBudget J ∨
      oddCount J=2 ∧ 6≤matchingBudget J) :
    antiRamsey n (3::J)=mixedValue n (3::J) := by
  have hl := matchedOrders hj.1
  have he := count_even_pos.mpr hj.2.2
  have ho := count_odd_pos.mpr hj.2.1
  have ht := count_components J
  by_cases hf : J.length=matchingBudget J
  · apply shortClassification (prependTriple hj) _ hn
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact hl.2 hf _ hi
  by_cases hu : 4≤oddCount J
  · exact pairRestore hj h2 hh hn (.inl hu)
  exact restorePriceBand hj h2 hh hn (by omega)

theorem twoOddTripleNine (h : IsMixed F) (h2 : 2∈F) (h3 : 3∈F)
    (hq : oddCount F=2) (hb : 9≤matchingBudget F)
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
  exact restoreWithPair hj h2' (fun _ hh _ => oneOddWithPair hj (by omega) h2' hh)
    (by rwa [←perm_total hp]) (.inr (.inl (by omega)))


/-- Each extra triple adds one to both the matching budget and the odd count.
For at least three longer odds no further numerical assumption is needed. -/
theorem reduceWithEdge {n : Nat} {F : List Nat} (h : IsMixed F) (h2 : 2∈F)
    (hs : 3≤longer F ∨ 2=longer F ∧ oddCount F+4≤matchingBudget F ∨
      longer F≤1 ∧ oddCount F+7≤matchingBudget F)
    (base : ∀ J, IsMixed J → 2∈J → 3∉J → oddCount J = longer F →
      oddCount J + matchingBudget F = oddCount F + matchingBudget J →
      ∀ u, J.sum≤u → antiRamsey u J=mixedValue u J)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases h3 : 3∈F
  · let J := F.erase 3
    have hp : F.Perm (3::J) := List.perm_cons_erase h3
    have ⟨he,ho,_⟩ := perm_parameters hp
    simp only [matchingBudget,oddCount] at he ho
    have hk : 2∈J := (List.mem_cons.mp (hp.mem_iff.mp h2)).resolve_left (by decide)
    have hu : longer F=longer J := by simp [perm_longer hp,longer]
    have hm := perm_total hp
    rw [List.sum_cons] at hm
    by_cases hj : oddCount J=0
    · exact oneOddWithPair h (by omega) h2 hn
    have ht : IsMixed J := ⟨fun i hi => h.1 _ (hp.mem_iff.mpr (by simp [hi])),
      count_odd_pos.mp (by omega),⟨2,hk,by decide⟩⟩
    have hh : longer J≤oddCount J := by
      suffices ∀ K : List Nat, longer K≤oddCount K from this J
      intro K
      induction K with
      | nil => exact Nat.le_refl 0
      | cons i K ih => rw [longer,oddCount];split <;> omega
    rw [perm_ar hp hn,perm_value hp]
    apply restoreWithPair ht hk _ (by rw [List.sum_cons];omega) (by omega)
    intro u hju _
    refine reduceWithEdge ht hk (by omega) (fun K hK h2 h3 h1 h2' =>
      base K hK h2 h3 (by omega) (by omega)) hju
  exact base F h h2 h3 (longer_eq h3).symm rfl _ hn
termination_by F.length
decreasing_by change J.length<F.length;rw [hp.length_eq,List.length_cons];omega

theorem edgeAtMostOneLong (h : IsMixed F) (h2 : 2∈F) (hf : longer F≤1)
    (hh : oddCount F+7 ≤ matchingBudget F) (hn : F.sum≤n) :
    antiRamsey n F=mixedValue n F := by
  apply reduceWithEdge h h2 (by omega) _ hn
  intro J hj h2 _ he _ u hu
  have := count_odd_pos.mpr hj.2.1
  exact oneOddWithPair hj (by omega) h2 hu

end
end MixedForest
