import MixedForest.NearLoop

/-! # A triple and arbitrary even paths of order at least four -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem tripleBase (hs : ∀ i∈J, 2≤i) (he : 1≤evenCount J)
    (ho : oddCount J=0) (h2 : 2 ∉ J) (hn : J.sum+3 ≤ n) :
    antiRamsey n (3::J) = mixedValue n (3::J) := by
  have ht := count_components J
  have hu := budgetNoPair hs h2
  by_cases hl : matchingBudget J < 3
  · have hh := sum_eq_twice_budget_add_oddCount J
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (show J.length=1 by omega)
    subst J
    have h4 : i=4 := by simp at hh;omega
    subst i
    exact tripleFourClassification (by simpa using hn)
  have h' : (3::J).sum=J.sum+3 := by simp [Nat.add_comm]
  have h0 := directPriceEq (F:=3::J) (n:=n) (by simp [h2]) h'
    (show matchingBudget (3::J)=matchingBudget J-1+2 by simp only [matchingBudget];omega)
    (show bonus J=bonus (3::J) by simp [bonus,evenCount])
  obtain ⟨hd,h1,h3⟩ := firstParents hs ho h2 (by omega) hn
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ (firstMixed hs he) (by omega))
  intro c hc
  apply Nat.le_of_not_gt;intro hk
  obtain ⟨_,hT,hK,hn',hp,hb,hc',_⟩ := firstTrial hd hn (by rwa [←h0]) rfl hc h1 h3
  have ho' := hd.order
  exact hT.matchingContradiction (by omega : 4≤matchingBudget J+1) (by omega)
    (fun _ hj hn => evenParentMono hs ho h2 (by omega) hj hn) hp hb
    (fun h => by have := hc' h;omega) hK hn'

/-- Number of odd components of order at least five. -/
def longer : List Nat → Nat
  | [] => 0
  | a::F => (if a=3 then 0 else a%2)+longer F

theorem perm_longer (hp : F.Perm J) : longer F=longer J := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [longer,ih]
  | swap => simp only [longer];omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem longer_eq (h3 : 3∉F) : longer F=oddCount F := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    have : i≠3 := fun h => h3 (by simp [h])
    simp [longer,this,ih (by intro h;exact h3 (by simp [h])),oddCount]

theorem longer_no (ho : ∀ i∈F, i%2=1 → i=3) : longer F = 0 := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    have h := ho i (by simp)
    rw [longer,ih (fun i hi => ho i (by simp [hi]))]
    split <;> omega

/-- An induction on actual triples. The all-even predecessor is included. -/
theorem reduceTriples {n : Nat} {F : List Nat} (h : IsMixed F) (h2 : 2∉F)
    (base : ∀ J, IsMixed J → 2∉J → 3∉J → oddCount J = longer F →
      ∀ u, J.sum≤u → antiRamsey u J=mixedValue u J)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases h3 : 3∈F
  · let J := F.erase 3
    have hp : F.Perm (3::J) := List.perm_cons_erase h3
    have he := (perm_parameters hp).2.2
    have hh := count_even_pos.mpr h.2.2
    rw [evenCount] at he
    have hs : ∀ i∈J, 2≤i := fun i hi => h.1 _ (hp.mem_iff.mpr (by simp [hi]))
    have h' : 2 ∉ J := fun he => h2 (hp.mem_iff.mpr (by simp [he]))
    have ht : longer F=longer J := by simp [perm_longer hp,longer]
    have hm := perm_total hp
    rw [List.sum_cons] at hm
    rw [perm_ar hp hn,perm_value hp]
    by_cases ho : oddCount J = 0
    · exact tripleBase hs (by omega) ho h' (by omega)
    have hj : IsMixed J := ⟨hs,count_odd_pos.mp (by omega),count_even_pos.mp (by omega)⟩
    rw [ht] at base
    have ih : ∀ u, J.sum ≤ u → antiRamsey u J=mixedValue u J :=
      fun _ h => reduceTriples hj h' base h
    exact restoreTriple hj h' (by omega) (ih _ (by omega)) (ih _ (by omega))
  exact base F h h2 h3 (longer_eq h3).symm n hn
termination_by F.length
decreasing_by change J.length < F.length; rw [hp.length_eq,List.length_cons];omega

theorem allTriples (h : IsMixed F) (h2 : 2∉F) (ho : ∀ i∈F, i%2=1 → i=3) (hn : F.sum≤n) :
    antiRamsey n F=mixedValue n F := by
  apply reduceTriples h h2 _ hn
  intro J hj _ _ he
  have := count_odd_pos.mpr hj.2.1
  have := longer_no ho
  omega

end
end MixedForest
