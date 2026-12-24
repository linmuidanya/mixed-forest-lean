import MixedForest.LaterCut

/-! # Exact transition and propagation beyond the first linear order -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


def soleExtra (F : List Nat) := if evenCount F=1 then 1 else 0

/-- This is precisely the open interval up to and including the first linear
host, read from the preceding host. A tie is linear. -/
def inBand (F : List Nat) (n : Nat) : Prop :=
  splitValue (n-1) (matchingBudget F-2) + soleExtra F <
    chooseTwo (F.sum-2)

theorem hostRoom (hd : 2≤d) (hs : 2*d+q+2≤n)
    (h : chooseTwo (2*d+q) ≤ splitValue (n-1) (d-1) + 1) :
    2*d+3*q+2≤n := by
  have h₁ := splitExact (by omega : d-1≤n-1)
  rw [show d-1+1=d by omega] at h₁
  have h₂ := twiceChoose d
  have h₃ := twiceChoose (2*d+q)
  apply Nat.le_of_not_gt;intro h₄
  have h₅ := Nat.mul_le_mul_left (d-1) (show n-1≤2*d+3*q by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h₅
  have hs₀ : 2*d*q ≤ d*d+q*q := by
    rcases Nat.le_total d q with hu|hu
    · have := Nat.mul_le_mul_left (q-d) hu
      rw [Nat.sub_mul,Nat.sub_mul] at this
      have := Nat.mul_le_mul_right d hu
      have := Nat.mul_le_mul_left q hu
      grind
    · have := Nat.mul_le_mul_left (d-q) hu
      rw [Nat.sub_mul,Nat.sub_mul] at this
      have := Nat.mul_le_mul_right q hu
      have := Nat.mul_le_mul_left d hu
      grind
  have h₆ := Nat.mul_le_mul_right (2*d+3*q) (show 1≤d by omega)
  have h₇ := Nat.mul_le_mul_right (n-1) (show 1≤d by omega)
  simp only [Nat.one_mul] at h₆ h₇ h₅
  have h₈ : d*(n-1)+(2*d+3*q) ≤ d*(2*d+3*q)+(n-1) := by omega
  rw [Nat.sub_mul,Nat.one_mul] at h₁
  have h₉ : splitValue (n-1) (d-1)+chooseTwo d+(n-1)=d*(n-1) := by omega
  grind

theorem afterBand (h : IsMixed F) (h2 : 2∉F) (h3 : 3∉F) (hq : 2≤oddCount F)
    (hn : F.sum≤n) (hout : ¬inBand F n)
    (hprev : antiRamsey (n-1) F=mixedValue (n-1) F) :
    antiRamsey n F=mixedValue n F := by
  let d := matchingBudget F-1
  have := h.sizes.1
  have he : d+1=matchingBudget F := by unfold d;omega
  have hb := (smallSide h h2 h3 rfl he hq).1
  have hN := sum_eq_twice_budget_add_oddCount F
  have hk : F.sum-2=2*d+oddCount F := by omega
  have hb' : matchingBudget F-2=d-1 := by omega
  have hl : chooseTwo (F.sum-2)≤splitValue (n-1) (matchingBudget F-2)+soleExtra F :=
    Nat.le_of_not_gt hout
  have hz : 2*d+3*oddCount F+2≤n := by
    apply hostRoom (by omega) (by omega)
    rw [←hk,←hb'];unfold soleExtra at hl;split at hl <;> omega
  have hr := splitStep (show matchingBudget F-2<n by omega)
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ h hn)
  intro c ha
  apply Nat.le_of_not_gt;intro ha'
  obtain ⟨G,hG⟩ := getRep c
  apply ha
  apply laterConnectedOrSplit hG h h2 h3 hq _ he hz
  rw [hprev,mixedValue_general (.inl h2)]
  rw [mixedValue_general (.inl h2)] at ha'
  simp only [show F.contains 2=false by simp [h2],Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at ha' ⊢
  unfold soleExtra at hl;omega

theorem forwardPropagation {n : Nat} (h : IsMixed F) (h2 : 2∉F) (h3 : 3∉F) (hq : 2≤oddCount F)
    (core : ∀ u, F.sum≤u → inBand F u → antiRamsey u F=mixedValue u F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases hv : inBand F n
  · exact core n hn hv
  apply afterBand h h2 h3 hq hn hv
  let d := matchingBudget F-1
  have := h.sizes.1
  have he : d+1=matchingBudget F := by unfold d;omega
  have hb := (smallSide h h2 h3 rfl he hq).1
  have hN := sum_eq_twice_budget_add_oddCount F
  have hl : chooseTwo (F.sum-2)≤splitValue (n-1) (matchingBudget F-2)+soleExtra F :=
    Nat.le_of_not_gt hv
  have hz : 2*d+3*oddCount F+2≤n := by
    apply hostRoom (by omega) (by omega)
    rw [show 2*d+oddCount F=F.sum-2 by omega,show d-1=matchingBudget F-2 by omega]
    unfold soleExtra at hl;split at hl <;> omega
  exact forwardPropagation h h2 h3 hq core (by omega)
termination_by n
decreasing_by omega


end
end MixedForest
