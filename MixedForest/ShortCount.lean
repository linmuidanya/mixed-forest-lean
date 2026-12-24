import MixedForest.Reseated

/-! # The one-edge triple family and its two smaller hosts -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem threesCounts (k : Nat) :
    matchingBudget (threes k)=k ∧ evenCount (threes k)=0 ∧
      (∀ a ∈ threes k, a=3) ∧ 2 ∉ threes k := by
  induction k with
  | zero => simp [threes,matchingBudget,evenCount]
  | succ k ih =>
    rw [threes_step]
    simp [matchingBudget,evenCount,ih.1,ih.2.1,ih.2.2.2,Nat.add_comm]
    exact ih.2.2.1

theorem shortSize (k : Nat) : (shortOrders k).sum=3*k+2 := by
  rw [shortOrders,List.sum_cons,threesSum];omega

theorem shortMixed (k : Nat) : IsMixed (shortOrders (k+1)) := by
  rw [shortOrders,threes_step]
  exact ⟨by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|hi
    · decide
    · decide
    rw [(threesCounts k).2.2.1 _ hi];decide,
    ⟨3,by simp,by decide⟩,⟨2,by simp,by decide⟩⟩

/-- Number of colors forcing k+1 triples and a separate edge.
Keeping k rather than k+1 as index makes the linear coefficient literal. -/
def shortPrice (k n : Nat) := max (chooseTwo (3*k+2)+2) (splitValue n k+3)

theorem shortValue (hn : 3*k+5 ≤ n) :
    mixedValue n (shortOrders (k+1))+1=shortPrice k n := by
  by_cases hh : n=(shortOrders (k+1)).sum
  · subst n
    have h2 : 2 ∈ shortOrders (k+1) := by simp [shortOrders]
    have h3 : 3 ∈ shortOrders (k+1) := by simp [shortOrders,threes_step]
    rw [mixedValue_spanning h2,ite_eq_left h3,shortPrice,shortSize]
    rw [show 3*(k+1)+2-3=3*k+2 by omega]
    have he := splitExact (n:=3*(k+1)+2) (b:=k) (by omega)
    have hA := twiceChoose (3*k+2)
    have hB := twiceChoose (k+1)
    have := Nat.zero_le (k*k)
    apply Eq.symm
    apply Nat.max_eq_left
    grind
  rw [mixedValue_general (.inr (by rw [shortSize] at *;omega)),shortPrice,shortSize]
  have h2 : (shortOrders (k+1)).contains 2 = true := by simp [shortOrders]
  have he : evenCount (shortOrders (k+1))=1 := by
    simp [shortOrders,evenCount,(threesCounts (k+1)).2.1]
  have hb : matchingBudget (shortOrders (k+1))-2=k := by
    simp only [shortOrders,matchingBudget,(threesCounts (k+1)).1];omega
  rw [h2,hb,ite_eq_left he,ite_eq_left rfl,show 3*(k+1)+2-2-1=3*k+2 by omega]
  omega

theorem shortDrop (hn : 3*k+9 ≤ n) :
    shortPrice k (n-4)+(n-1)+3*k ≤ shortPrice (k+1) n := by
  have he := splitExact (n:=n) (b:=k+1) (by omega)
  have he' := splitExact (n:=n-4) (b:=k) (by omega)
  have hA := twiceChoose (3*(k+1)+2)
  have hB := twiceChoose (3*k+2)
  have hC := nextChoose (k+1)
  have hD := twiceChoose (k+1)
  have hh := congrArg (k*·) (show n-4+4=n by omega)
  have hq : splitValue (n-4) k+(n-1)+3*k=splitValue n (k+1) := by grind
  have hh1 : chooseTwo (3*(k+1)+2)=chooseTwo (3*k+2)+9*k+9 := by grind
  have hh2 : n≤6*k+10 ∨ chooseTwo (3*k+2)+2≤splitValue (n-4) k+3 := by
    by_cases hs : n≤6*k+10
    · exact .inl hs
    have := Nat.mul_le_mul_left k (show 6*k+6 ≤ n-4 by omega)
    right;grind
  unfold shortPrice
  omega

theorem shortBefore (k n : Nat) : shortPrice k (n-1) ≤ shortPrice k n := by
  have hv := Nat.mul_le_mul_left k (Nat.sub_le n 1)
  unfold shortPrice splitValue
  omega

theorem fold4Value (hn : 3*k+9 ≤ n) :
    antiRamsey n (4::threes (k+1))+1 = shortPrice (k+1) n := by
  have hp : (4::threes (k+1)).Perm (threes (k+1)++[4]) :=
    List.perm_append_comm (l₁:=[4]) (l₂:=threes (k+1))
  have ht : (4::threes (k+1)).sum=3*k+7 := by rw [List.sum_cons,threesSum];omega
  have hh := perm_total hp
  have h4 : antiRamsey n (threes (k+1)++[4])=mixedValue n (threes (k+1)++[4]) :=
    triplesFour k (by change (threes (k+1)++[4]).sum≤n;omega)
  rw [perm_ar hp (by omega),h4,←perm_value hp]
  have hb : matchingBudget (4::threes (k+1))=k+1+2 := by
    simp only [matchingBudget,(threesCounts (k+1)).1];omega
  have h2 : 2 ∉ (4::threes (k+1)) := by simp [(threesCounts (k+1)).2.2.2]
  have he : 1=bonus (4::threes (k+1)) := by
    simp [bonus,evenCount,(threesCounts (k+1)).2.1]
  rw [directPriceEq h2 ht hb he,directPrice,shortPrice,show 3*k+7-2=3*(k+1)+2 by omega]

end
end MixedForest
