import MixedForest.VividLevel

/-! # The exact budgets for restoring a three-vertex path -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


/-- The parameters of a no-edge parent with at least two odd components.
The integer d is the floor of half the total order. -/
structure RestoreData (N d q b η : Nat) : Prop where
  order : N = 2*b+q+4
  parity : d = N/2
  odds : 2 ≤ q
  matchBudget : q ≤ b
  bonus : η ≤ 1
  two : η=0 → q+2 ≤ b

theorem RestoreData.range (h : RestoreData N d q b η) :
    5 ≤ d ∧ 2*d ≤ N ∧ N ≤ 2*d+1 ∧ 3*q+3 ≤ 2*d ∧ 2 ≤ b ∧ 2 ≤ q ∧
    (d=5 → N=10 ∧ q=2 ∧ b=2) ∧ (N=12 → b=3 ∧ q=2) ∧
    (N=13 → b=3 ∧ q=3) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  omega

theorem RestoreData.equation (h : RestoreData N d q b η) :
    2*(chooseTwo (N-2)+chooseTwo (b+1)) =
      b*(5*b+4*q+7)+(q+1)*(q+2) := by
  have h1 := twiceChoose (N-2)
  have h2 := twiceChoose (b+1)
  rw [show N-2=2*b+q+2 by have := h.order;omega] at *
  grind

theorem RestoreData.top (h : RestoreData N d q b η) :
    chooseTwo (N-2)+chooseTwo (b+1)+5*b ≤ 2*b*N+η := by
  have he := h.equation
  have ho := h.order
  subst N
  have h1 := h.matchBudget
  have h2 := h.range
  have h3 := h.two
  have h4 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h1 2)
  by_cases hz : b=2
  · have hq : q=2 := by omega
    subst b q
    omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ b)
  subst b
  have := Nat.zero_le (a*a)
  grind

theorem RestoreData.low (h : RestoreData N d q b η) :
    b*(N+2*d)+η < chooseTwo (N-2)+chooseTwo (b+1)+b*(2*b+2) ∧
    (b*(N+2*d)+η ≥ chooseTwo (N-2)+chooseTwo (b+1)+b*(2*b+1) →
       N=2*d ∧ q=2 ∧ b ≤ 5) := by
  have he := h.equation
  have ho := h.order
  subst N
  have ha := h.range
  have hb := h.bonus
  have h1 := Nat.mul_le_mul_left b (show 2*d ≤ 2*b+q+4 by omega)
  have h2 := Nat.mul_le_mul (show 3 ≤ q+1 by omega) (show 4 ≤ q+2 by omega)
  constructor
  · obtain ⟨a,hb'⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
    subst b
    have := Nat.zero_le (a*a)
    by_cases ha' : a=0
    · subst a;grind
    have := Nat.le_mul_of_pos_right a (show 0 < a by omega)
    grind
  intro hh
  have h3 : 3*q ≤ 3*b := by have := h.matchBudget;omega
  have hsmall : b ≤ 5 := by
    by_cases hs : 6 ≤ b
    · obtain ⟨a,hb'⟩ := Nat.exists_eq_add_of_le hs
      subst b
      have := Nat.zero_le (a*a)
      grind
    omega
  have hq : q = 2 := by
    by_cases hq : 3 ≤ q
    · have := Nat.mul_le_mul (show 4 ≤ q+1 by omega) (show 5 ≤ q+2 by omega)
      have h4 : 7*b ≤ b*b+12 := by
        by_cases ht : b ≤ 3
        · have := Nat.mul_le_mul_left b ht
          have := Nat.mul_le_mul (show 3 ≤ b by omega) (show 3 ≤ b by omega)
          have hb' : b=3 := by omega
          subst b;decide
        obtain ⟨a,hb'⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ b)
        subst b
        have := Nat.zero_le (a*a)
        grind
      grind
    omega
  exact ⟨by have := h.parity;omega,hq,hsmall⟩


def directPrice (N b η n : Nat) : Nat :=
  max (chooseTwo (N-2)+2) (splitValue n b + 2 + η)

theorem directPriceEq (h : 2 ∉ F) (hn : F.sum=N) (hb : matchingBudget F=b+2)
    (hη : η=bonus F) :
    mixedValue n F+1=directPrice N b η n := by
  rw [mixedValue_general (.inl h),hn,hb,hη]
  rw [ite_eq_right (show F.contains 2 ≠ true by simp [h])]
  unfold directPrice bonus
  rw [Nat.sub_zero,show b+2-2=b by omega]
  omega

theorem splitFirstDel (hb : 2 ≤ b) (hn : b+2 ≤ n) :
    splitValue n b = splitValue (n-1) (b-1) + (n-1) ∧
    splitValue n b = splitValue (n-3) (b-1) + (n+2*b-3) := by
  have h1 := splitExact (b:=b) (n:=n) (by omega)
  have h2 := splitExact (b:=b-1) (n:=n-1) (by omega)
  have h3 := splitExact (b:=b-1) (n:=n-3) (by omega)
  rw [show b-1+1=b by omega] at h2 h3
  have := nextChoose b
  have h4 := congrArg ((b-1)*·) (show n-1+1=n by omega)
  have h5 := congrArg ((b-1)*·) (show n-3+3=n by omega)
  have h6 := congrArg (·*n) (show b-1+1=b by omega)
  grind

theorem restoreBounds (h : RestoreData N d q b η) (hn : N ≤ n)
    (hc : K₀ = chooseTwo (N-2)+2+ξ) (hl : K₀ = splitValue n b+2+η+L₀) :
    n+5 ≤ 2*N+ξ ∧ N+2*d ≤ n+2*b+L₀+1 ∧
    (n+2*b+L₀ < N+2*d → N=2*d ∧ q=2 ∧ n ≤ N+5) := by
  have ho := h.order
  have hr := h.range
  have hu := splitExact (n:=n) (b:=b) (by omega)
  have ht := h.top
  have ha := h.low
  have h1 : n+5 ≤ 2*N+ξ := by
    have := Nat.le_mul_of_pos_left ξ (show 0 < b by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    grind
  have h2 : N+2*d ≤ n+2*b+L₀+1 := by
    apply Nat.lt_succ_iff.mp
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    have := Nat.le_mul_of_pos_left L₀ (show 0 < b by omega)
    grind
  refine ⟨h1,h2,?_⟩
  intro he
  have hu' := Nat.mul_le_mul_left b (show n+2*b+L₀+1 ≤ N+2*d by omega)
  have hh := Nat.le_mul_of_pos_left L₀ (show 0 < b by omega)
  obtain ⟨h₁,h₂,h₃⟩ := ha.2 (by grind)
  omega



end
end MixedForest
