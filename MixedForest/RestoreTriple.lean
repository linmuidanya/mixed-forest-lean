import MixedForest.HighJoin

/-! # Restoration of arbitrary triples without a two-vertex component -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem budgetNoPair (hf : ∀ k ∈ F, 2 ≤ k) (h2 : 2 ∉ F) :
    oddCount F + 2*evenCount F ≤ matchingBudget F := by
  induction F with
  | nil => decide
  | cons i F ih =>
    have hi := hf i (by simp)
    have he : i≠2 := fun e => h2 (by simp [e])
    have h := ih (fun j hj => hf j (by simp [hj])) (fun h => h2 (by simp [h]))
    simp only [oddCount,evenCount,matchingBudget]
    omega

theorem prependTriple (hj : IsMixed J) : IsMixed (3::J) := by
  refine ⟨?_,⟨3,by simp,by decide⟩,?_⟩
  · intro i hi;rcases List.mem_cons.mp hi with rfl|h
    · decide
    exact hj.1 i h
  obtain ⟨e,he,he'⟩ := hj.2.2
  exact ⟨_,by simp [he],he'⟩

theorem restoringData (hj : IsMixed J) (h2 : 2 ∉ J) :
    RestoreData (J.sum+3) ((J.sum+3)/2) (oddCount J+1)
      (matchingBudget J-1) (bonus J) := by
  have hu := budgetNoPair hj.1 h2
  have ho := count_odd_pos.mpr hj.2.1
  have he := count_even_pos.mpr hj.2.2
  have hs := sum_eq_twice_budget_add_oddCount J
  unfold bonus
  split <;> constructor <;> omega

/-- Transfer at one actual host. Both parents use the same smaller forest,
on complete hosts of orders n-1 and n-3. -/
theorem restoreTriple (hj : IsMixed J) (h2 : 2 ∉ J) (hn : J.sum+3 ≤ n)
    (h1 : antiRamsey (n-1) J = mixedValue (n-1) J)
    (h3 : antiRamsey (n-3) J = mixedValue (n-3) J) :
    antiRamsey n (3::J) = mixedValue n (3::J) := by
  have he := hj.sizes.1
  have h' : (3::J).sum = J.sum+3 := by simp [Nat.add_comm]
  have h0 := directPriceEq (F:=3::J) (n:=n) (by simp [h2]) h'
    (show matchingBudget (3::J)=matchingBudget J-1+2 by simp only [matchingBudget];omega)
    (show bonus J=bonus (3::J) by simp [bonus,evenCount])
  have hp (i : Nat) : mixedValue i J+1 =
      directPrice (J.sum+3-3) (matchingBudget J-1-1) (bonus J) i :=
    directPriceEq h2 (by omega) (by omega) rfl
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ (prependTriple hj) (by omega))
  intro c ha
  apply Nat.le_of_not_gt;intro hk
  obtain ⟨D,ht,hw,hl,hu⟩ := restoreTrial (restoringData hj h2) hn (by rw [←h0];exact hk)
    rfl ha (by rw [h1,hp]; exact Nat.le_refl _) (by rw [h3,hp];exact Nat.le_refl _)
  exact noRestoreTrial hw ht (restoringData hj h2) hl hu hj h2

theorem triplesRestore {t : Nat} (hj : IsMixed J) (h2 : 2 ∉ J)
    (ha : ∀ i, J.sum ≤ i → antiRamsey i J=mixedValue i J)
    (hn : (List.replicate t 3 ++ J).sum ≤ n) :
    antiRamsey n (List.replicate t 3 ++ J)=mixedValue n (List.replicate t 3 ++ J) := by
  induction t generalizing n with
  | zero => exact ha n hn
  | succ t ih =>
    have h (i : Nat) : IsMixed (List.replicate i 3 ++ J) := by
      induction i with
      | zero => exact hj
      | succ i hi => rw [List.replicate_succ,List.cons_append];exact prependTriple hi
    rw [List.replicate_succ,List.cons_append] at *
    rw [List.sum_cons] at hn
    exact restoreTriple (h t) (by simp [h2]) (by omega) (ih (by omega)) (ih (by omega))

theorem triplesFour (t : Nat) (hn : (List.replicate (t+1) 3 ++ [4]).sum ≤ n) :
    antiRamsey n (List.replicate (t+1) 3 ++ [4]) =
      mixedValue n (List.replicate (t+1) 3 ++ [4]) := by
  have he : List.replicate (t+1) 3 ++ [4] = List.replicate t 3 ++ [3,4] := by
    clear hn
    induction t with
    | zero => rfl
    | succ t ih => simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at *;exact ih
  rw [he] at hn ⊢
  have hj : IsMixed [3,4] := by
    exact ⟨by simp,⟨3,by simp,by decide⟩,⟨4,by simp,by decide⟩⟩
  exact triplesRestore hj (by simp) (fun _ h => tripleFourClassification (by simpa using h)) hn

end
end MixedForest
