import MixedForest.TightPeel

/-! # The smaller palette with two even components -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {s M r l g E Z v₀ K D : Nat}

def twoTarget (s n : Nat) :=
  max (chooseTwo (2*s)+2) (splitValue n (s-1)+2)

theorem twoLate (hs : 2 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : twoTarget s n ≤ K) (he : K < pairTarget s n) :
    K = splitValue n (s-1)+2 ∧ 5*s+3 ≤ 2*n := by
  unfold twoTarget at hk
  unfold pairTarget at he
  by_cases h : 2*n ≤ 5*s+2
  · have := pairFirstComparison (by omega) hn h
    omega
  omega

theorem twoLinear (hs : 2 ≤ s) (hn : 2*s+2 ≤ M) :
    splitValue (M+2) (s-1)+2 = splitValue M (s-1)+1+(2*s-1) := by
  rw [splitRowsAdd (by omega)]
  omega

theorem twoPriceId (hs : 2 ≤ s) (hn : 2*s+2 ≤ M) :
    2*(splitValue (M+2) (s-1)+2) + (s-1)*s =
      2*chooseTwo (2*s)+2 + 2*(s-1)*(M-2*s+1) := by
  have h1 := splitExact (n:=M+2) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := twiceChoose (2*s)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 2+a-1=a+1 by omega] at h1 ⊢
  have h4 := congrArg ((a+1)*·) (show M-2*(2+a)+2*(2+a)=M by omega)
  grind

theorem lowIndexCost (hs : 3 ≤ s) (hr : r+j=2*s) (hj : 1 ≤ j)
    (hj' : j ≤ s-1) (hm : 2*s+2 ≤ M) (ht : 5*s ≤ 2*M+1) :
    2*(splitValue M (s-1)+1) = 2*(chooseTwo r + j*(M-r)) +
      (s-1-j)*(2*M+3*j-(5*s+2)) := by
  have h1 := splitExact (n:=M) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := twiceChoose r
  have h4 := congrArg (j*·) (show M-r+r=M by omega)
  have h5 := congrArg (r*·) hr
  have h6 := congrArg (j*·) hr
  have h7 := congrArg (s*·) hr
  have h8 := congrArg ((s-1-j)*·) (show 2*M+3*j-(5*s+2)+(5*s+2)=2*M+3*j by omega)
  have h9 := congrArg (·*M) (show s-1-j+j=s-1 by omega)
  have h10 := congrArg (·*M) (show s-1+1=s by omega)
  have h11 := congrArg (·*j) (show s-1-j+j+1=s by omega)
  have h12 := congrArg (·*s) (show s-1-j+j+1=s by omega)
  have h13 := show s-1-j+j+1=s by omega
  grind

theorem smallExterior (hs : 3 ≤ s) (hm : 2*s+2 ≤ M)
    (hv : v₀+Z=M) (he : E ≤ (s-1)*v₀)
    (hx : 2*K + s ≤ s*Z)
    (hk : splitValue M (s-1)+1 ≤ E+K) : Z < s := by
  have h1 := splitExact (n:=M) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := congrArg ((s-1)*·) hv
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 3+a-1=a+2 by omega] at h1 h3 he hk
  have := Nat.mul_le_mul_left (a+1) h
  grind


/-- With a nonempty exterior we keep the full unit lost in the
Erdős--Gallai estimate before comparing the two linear coefficients. -/
theorem exteriorGap (hr : r+j=2*s) (hr' : s+1 ≤ r) (hz : 0 < Z)
    (hz' : Z < s) (hc : E ≤ chooseTwo r) (he : 2*E ≤ l*(r-1))
    (hx : 2*K + (2*s+2-l) ≤ (2*s+2-l)*Z) :
    2*(E+K)+(j+2)+(r-l)*(r-1-Z) ≤ 2*chooseTwo r + (j+2)*Z := by
  have h1 : 2*E+(r-l)*(r-1) ≤ 2*chooseTwo r := by
    by_cases h : r ≤ l
    · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul]
      omega
    have := twiceChoose r
    have h0 := congrArg (·*(r-1)) (show r-l+l=r by omega)
    have h2 := congrArg (r*·) (show r-1+1=r by omega)
    grind
  have h2 := Nat.mul_le_mul_right (Z-1) (show 2*s+2-l ≤ j+2+(r-l) by omega)
  have h3 := congrArg ((2*s+2-l)*·) (show Z-1+1=Z by omega)
  have h4 := congrArg ((j+2+(r-l))*·) (show Z-1+1=Z by omega)
  have h5 := congrArg ((r-l)*·) (show r-1-Z+Z=r-1 by omega)
  rw [Nat.mul_succ] at h3 h4
  rw [Nat.add_mul _ (r-l) Z] at h4
  rw [Nat.mul_add] at h5
  omega

theorem mixedIndexChoice (hs : 3 ≤ s) (hr : r+j=2*s) (hj : 1 ≤ j)
    (hj' : j ≤ s-1) (hm : 2*s+2 ≤ M) (ht : 5*s ≤ 2*M+1)
    (hv : v₀+Z=M) (hV : r ≤ v₀) (hz' : Z < s)
    (h0 : Z=0 → K=0) (hc : E ≤ chooseTwo r)
    (hx : 0 < Z → 2*(E+K)+(j+2)+(r-l)*(r-1-Z) ≤ 2*chooseTwo r+(j+2)*Z)
    (hmin : splitValue M (s-1)+1 ≤ D)
    (hd : D ≤ E + j*(v₀-r)+K)
    (hmain : j=1 → r < v₀ → splitValue M (s-1)+1+(2*s-1) ≤ D+5)
    (hpart : j=1 → 0 < Z → splitValue M (s-1)+1+(2*s-1) ≤ D+7+2*(r-l)) :
    Z=0 ∧ j=s-1 ∧ chooseTwo r+j*(M-r) ≤ D := by
  have hp := lowIndexCost hs hr hj hj' hm ht
  have hh := congrArg (j*·) (show M-r=v₀-r+Z by omega)
  rw [Nat.mul_add] at hh
  have he : 0 < Z → False := by
    intro h
    have he := hx h
    rw [Nat.add_mul] at he
    by_cases h2 : 2 ≤ j
    · have hw := Nat.mul_le_mul_right Z h2
      omega
    have heq : j=1 := by omega
    subst j
    simp only [Nat.one_mul] at he hp hh hd
    have hm' := hpart rfl h
    by_cases h5 : 5 ≤ s
    · have := Nat.mul_le_mul_left (r-l) (show 4 ≤ r-1-Z by omega)
      rw [Nat.mul_comm _ 4] at this
      omega
    have hcost : 1 ≤ (s-1-1)*(2*M+3*1-(5*s+2)) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hz : Z=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt he)
  have hK := h0 hz
  rw [hz,Nat.mul_zero] at hh
  refine ⟨hz,?_,by omega⟩
  by_cases h2 : j=1
  · have := hmain h2 (by omega)
    by_cases h3 : s=3
    · rw [show s-1-j=1 by omega,Nat.one_mul] at hp
      omega
    omega
  by_cases hl : j=s-1
  · exact hl
  have hcost : 1 ≤ (s-1-j)*(2*M+3*j-(5*s+2)) :=
    Nat.mul_pos (by omega) (by omega)
  omega

end
end MixedForest
