import MixedForest.OddPath

/-! # First host intervals in both parities -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {s : Nat}

/-- Distinguish a real edge of the target before folding the other paths
into one odd component. -/
theorem keepEdge (h2 : 2 ∈ F) : contained F [(F.erase 2).sum, 2] :=
  cutPair ((List.perm_cons_erase h2).trans (List.perm_append_comm (l₁ := [2]) (l₂ := F.erase 2)))

theorem oddFirstComparison (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hi : 2*n+2 ≤ 5*s) : splitValue n (s-1) ≤ chooseTwo (2*s-1) := by
  have h1 := splitExact (n:=n) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := twiceChoose (2*s-1)
  have h4 := Nat.mul_le_mul_left (s-1) hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 2+a-1=a+1 by omega] at h1 h4
  rw [show 2*(2+a)-1=2*a+3 by omega] at h3 ⊢
  grind

theorem pairFirstComparison (hs : 1 ≤ s) (hn : 2*s+4 ≤ n)
    (hi : 2*n ≤ 5*s+2) : splitValue n (s-1)+1 ≤ chooseTwo (2*s) := by
  have h1 := splitExact (n:=n) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := twiceChoose (2*s)
  have h4 := Nat.mul_le_mul_left (s-1) hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 1+a-1=a by omega] at h1 h4 ⊢
  grind

theorem oddInitialNoEdge (h : IsMixed F) (hn : F.sum ≤ n)
    (hs : F.sum = 2*s+1) (h2 : 2 ∉ F) (hi : 4*n+9 ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  have := h.sizes
  have hk : 2 ≤ s := by omega
  have hn' : 2*s+1 ≤ n := by omega
  refine Nat.le_antisymm ?_ (classification_lower n F h hn)
  have ht := monotoneAR (n:=n) (cut_one F) (by simpa)
  rw [hs] at ht
  have hu := Nat.le_trans ht (oddPathUpper hk hn')
  have := oddFirstComparison hk hn' (by omega)
  rw [mixedValue_general (.inl h2)]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [show (if F.contains 2 then 1 else 0)=0 by simp [h2],show F.sum-2-0=2*s-1 by omega]
  omega

theorem oddInitialWithEdge (h : IsMixed F) (hn : F.sum < n)
    (hs : F.sum = 2*s+3) (h2 : 2 ∈ F) (hi : 4*n+11 ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  have := h.sizes
  have hk : 1 ≤ s := by omega
  have hn' : 2*s+4 ≤ n := by omega
  refine Nat.le_antisymm ?_ (classification_lower n F h (by omega))
  have hh := perm_total (List.perm_cons_erase h2)
  rw [List.sum_cons] at hh
  have ht := monotoneAR (n:=n) (keepEdge h2) (by simp;omega)
  rw [show (F.erase 2).sum=2*s+1 by omega,singleEdgeNonspanning hk hn'] at ht
  have hv := oddEdgePalette hk hn'
  unfold pairTarget at hv
  have := pairFirstComparison hk hn' (by omega)
  rw [mixedValue_general (.inr hn)]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [show (if F.contains 2 then 1 else 0)=1 by simp [h2],show F.sum-2-1=2*s by omega]
  omega

def initialPrice (F : List Nat) : Nat :=
  if F.sum % 2 = 0 then if 2 ∈ F then 14 else 6
  else if 2 ∈ F then 11 else 9

theorem initialClassification (h : IsMixed F) (hn : F.sum ≤ n)
    (hi : 4*n+initialPrice F ≤ 5*F.sum) :
    antiRamsey n F = mixedValue n F := by
  by_cases h2 : 2 ∈ F
  · by_cases he : F.sum = n
    · subst n
      rw [mixedValue_spanning h2,spanningWithPair h h2]
    by_cases hp : F.sum % 2 = 0
    · exact earlyClassification h hn hp (.inr (by omega)) (by simpa [initialPrice,hp] using hi)
    have := h.sizes
    exact oddInitialWithEdge (s:=(F.sum-3)/2) h (by omega) (by omega) h2
      (by simpa [initialPrice,hp,h2] using hi)
  by_cases hp : F.sum % 2 = 0
  · exact earlyClassification h hn hp (.inl h2) (by simpa [initialPrice,hp] using hi)
  have := h.sizes
  exact oddInitialNoEdge (s:=F.sum/2) h hn (by omega) h2
    (by simpa [initialPrice,hp,h2] using hi)

end
end MixedForest
