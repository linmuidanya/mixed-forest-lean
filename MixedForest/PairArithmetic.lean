import MixedForest.ConeCore

/-!
# One odd path and a reserve: finite comparisons

All bounds are integral and use the actual host order. In particular,
the comparison at the larger of the two palette prices does not require
rounding a real intersection.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

variable {s M y₀ l z r j K v₀ E A D X B μ : Nat}

theorem pairRows (hs : 3 ≤ s) (hm : 2*s+2 ≤ M)
    (hl : splitValue M (s-1)+2 ≤ E) :
    (s+1)*M < 2*E+(s+1) := by
  have hh := splitExact (b:=s-1) (n:=M) (by omega)
  have ht := twiceChoose (s-1+1)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [show 3+a-1 = a+2 by omega] at *
  have := Nat.zero_le (a*b)
  have := Nat.zero_le (a*a)
  grind

theorem pairSlack (hs : 2 ≤ s) (hm : 2*s+1 ≤ M)
    (hk : pairTarget s (M+2) ≤ K) :
    2*chooseTwo (2*s) + 4 + (s-1) * (2*(M-2*s+1)-s) ≤ 2*K := by
  have h1 := splitExact (n:=M+2) (b:=s-1) (by omega)
  have h2 := twiceChoose (s-1+1)
  have h3 := twiceChoose (2*s)
  have h4 : splitValue (M+2) (s-1) + 3 ≤ K :=
    Nat.le_trans (Nat.le_max_right _ _) hk
  have h5 : chooseTwo (2*s) + 2 ≤ K :=
    Nat.le_trans (Nat.le_max_left _ _) hk
  by_cases h : 2*(M-2*s+1) < s
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*(M-2*s+1) ≤ s),Nat.mul_zero]
    omega
  have h6 : (s-1)* (2*(M-2*s+1)-s) + (s-1)*s + 4*(s-1)*s =
      (s-1)*(2*M+2) := by
    rw [show 4*(s-1)*s = (s-1)*(4*s) by grind,← Nat.mul_add,← Nat.mul_add]
    congr 1
    omega
  have h7 := congrArg (·*(M+2)) (show s-1+1 = s by omega)
  have h8 := congrArg (·*s) (show s-1+1 = s by omega)
  rw [show s-1+1=s by omega] at h2
  grind

theorem splitRowsAdd (hr : j ≤ r) :
    splitValue (r+z) j = splitValue r j + j*z := by
  have h1 := splitExact hr
  have h2 := splitExact (n:=r+z) (b:=j) (by omega)
  grind

theorem shortRows (hs : 3 ≤ s) (hl : s+2 ≤ l) (hy : 2*s+2 ≤ M)
    (hm : v₀+z = M) (he : E ≤ (s-1)*v₀)
    (hz : 0 < z → 2*X + (2*s+2-l) ≤ (2*s+2-l)*z)
    (hc : splitValue M (s-1)+2 ≤ E+X) : z < s := by
  apply Nat.lt_of_not_ge
  intro h
  have h1 := splitExact (n:=M) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 := hz (by omega)
  have h4 := Nat.mul_le_mul_right (z-1) (show 2*s+2-l ≤ s by omega)
  have h5 := Nat.mul_le_mul_left (s-2) (show s-1 ≤ z-1 by omega)
  rw [Nat.mul_sub, Nat.mul_one] at h4 h5
  have h6 := congrArg ((s-1)*·) hm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [show 3+a-1=a+2 by omega,show 3+a-2=a+1 by omega] at *
  have hh := Nat.mul_le_mul_right z (show 2*(3+a)+2-l ≤ a+3 by omega)
  have hx := Nat.mul_le_mul_right (z-1) (show 2*(3+a)+2-l ≤ a+3 by omega)
  have ht := Nat.mul_le_mul_left (a+1) (show a+2 ≤ z-1 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at hx ht
  grind


/-- The projected core is sufficiently dense only at deletion index one. -/
theorem higherIndexCap (_hs : 3 ≤ s) (hj : 2 ≤ j)
    (hr : r+j=2*s) (hr' : s+1 ≤ r) (hl : l ≤ 2*s)
    (hc : B ≤ chooseTwo r) (he : 2*B ≤ l*(r-1)) (hz : z < s)
    (hx : 2*X ≤ (2*s+2-l)*z) : B+X ≤ chooseTwo r + j*z := by
  by_cases ht : r ≤ l
  · have h1 := Nat.mul_le_mul_right z (show 2*s+2-l ≤ 2*j by omega)
    rw [Nat.mul_assoc] at h1
    omega
  have h1 := twiceChoose r
  have h2 := Nat.mul_le_mul_right z (show 2*s+2-l ≤ 2*j+(r-l) by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_left (r-l) (show z ≤ r-1 by omega)
  have h4 := congrArg (·*(r-1)) (show r-l+l=r by omega)
  have h5 := congrArg (r*·) (show r-1+1=r by omega)
  grind

theorem higherIndex (hs : 3 ≤ s) (hj : 2 ≤ j)
    (hr : r+j=2*s) (hr' : s+1 ≤ r) (hm : 2*s+2 ≤ M)
    (hk : pairTarget s (M+2) ≤ K) :
    chooseTwo r + j*(M-r) + (2*s-1) < K := by
  have ht := pairSlack (by omega) (by omega) hk
  have h1 := twiceChoose r
  have h2 := twiceChoose (2*s)
  have h3 := congrArg (j*·) (show M-r+r=M by omega)
  have h4 := congrArg (·*r) hr
  have h5 := congrArg (·*j) hr
  have h6 := congrArg (·*s) hr
  have h7 := congrArg (·*s) (show 2*s-1+1=2*s by omega)
  have h8 := Nat.mul_le_mul_left j
    (show 2*M+2 ≤ 5*s+(2*(M-2*s+1)-s) by omega)
  have h9 := Nat.mul_le_mul_right (2*(M-2*s+1)-s) (show j ≤ s-1 by omega)
  have hh := Nat.mul_le_mul_left (s-1-j) (show 4 ≤ 3*j by omega)
  have h10 := congrArg (·*j) (show s-1-j+j+1=s by omega)
  have h11 := congrArg (·*4) (show s-1-j+j+1=s by omega)
  grind

theorem firstIndexArithmetic (hs : 3 ≤ s) (hm : 2*s+2 ≤ M)
    (hk : pairTarget s (M+2) ≤ K) :
    2*chooseTwo (2*s-1) + 3*(M-2*s+1) + min 14 (4*s-2) < 2*K+2 := by
  have ht := pairSlack (by omega) (by omega) hk
  have h1 := nextChoose (2*s-1)
  rw [show 2*s-1+1=2*s by omega] at h1
  by_cases ha : s ≤ 4
  · have h2 := Nat.mul_le_mul_right (2*(M-2*s+1)-s) (show 2 ≤ s-1 by omega)
    omega
  have h2 := Nat.mul_le_mul_right (2*(M-2*s+1)-s) (show 4 ≤ s-1 by omega)
  omega


theorem firstIndex (hs : 3 ≤ s) (hr : r+1=2*s)
    (hl : l ≤ 2*s) (hM : 2*s+2 ≤ M)
    (hm : v₀+z=M) (hv : r ≤ v₀)
    (hb : B ≤ chooseTwo r) (he : 2*B ≤ l*(r-1)) (hz : z < s)
    (hx : 0 < z → 2*X + (2*s+2-l) ≤ (2*s+2-l)*z) (hx0 : z=0 → X=0)
    (hk : pairTarget s (M+2) ≤ K)
    (hd : K ≤ B+(v₀-r)+X+(2*s-1))
    (h1 : r < v₀ → K ≤ B+(v₀-r)+X+5)
    (h2 : 0 < z → K ≤ B+(v₀-r)+X+7+2*(r-l)) : False := by
  have ht := firstIndexArithmetic hs hM hk
  rw [show 2*s-1=r by omega] at ht
  by_cases hz0 : z = 0
  · have := hx0 hz0
    have := h1 (by omega)
    omega
  have hu := h2 (by omega)
  have ha := hx (by omega)
  have h3 := Nat.mul_le_mul_right (z-1) (show 2*s+2-l ≤ 3+(r-l) by omega)
  have h4 := congrArg ((2*s+2-l)*·) (show z-1+1=z by omega)
  rw [Nat.mul_succ] at h4
  have h6 : 2*B + (r-l)*(r-1) ≤ 2*chooseTwo r := by
    by_cases h : r ≤ l
    · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul]
      omega
    have ht := twiceChoose r
    have h7 := congrArg (·*(r-1)) (show r-l+l=r by omega)
    have h8 := congrArg (r*·) (show r-1+1=r by omega)
    grind
  have hs1 := congrArg ((r-l)*·) (show z-1+1=z by omega)
  by_cases hs4 : s < 4
  · have h7 := Nat.mul_le_mul_left (r-l) (show z-1 ≤ r-1 by omega)
    rw [Nat.add_mul] at h3
    omega
  have h7 := Nat.mul_le_mul_left (r-l) (show z-1+4 ≤ r-1 by omega)
  rw [Nat.add_mul] at h3
  rw [Nat.mul_add,Nat.mul_comm _ 4] at h7
  omega


theorem fullIndex (hs : 3 ≤ s) (hz : 2 ≤ z) (ha : A+2 ≤ s)
    (hc : B+μ=chooseTwo (2*s)) (hb : A*(2*s-1) ≤ 2*μ)
    (ho : 0 < A → 2*s-2 ≤ μ)
    (hx : 2*X + (2+A) ≤ (2+A)*z)
    (hk : pairTarget s (2*s+z+2) ≤ K)
    (hd : K ≤ B+X+(2*s-1)) (hd' : K ≤ B+X+5+2*A) :
    μ+5 ≤ 2*s := by
  have hl := pairSlack (by omega) (by omega) hk
  rw [Nat.add_sub_cancel_left] at hl
  let t := 2*(z+1)-s
  have hv : 2*μ+4+(s-1)*t ≤ (2+A)*(z-1)+min (4*s-2) (10+4*A) := by
    have h := congrArg ((2+A)*·) (show z-1+1=z by omega)
    rw [Nat.mul_succ] at h
    unfold t
    omega
  by_cases hsmall : s ≤ 5
  · have hh := Nat.mul_le_mul_left (2+A) (show z-1 ≤ 1+(z-2) by omega)
    have hq := Nat.mul_le_mul_right (z-2) (show 2+A ≤ 2*(s-1) by omega)
    have hr := Nat.mul_le_mul_left (s-1) (show 2*(z-2)+(6-s) ≤ t by unfold t;omega)
    rw [Nat.mul_add] at hr hh
    rw [show 2*(s-1)*(z-2)=(s-1)*(2*(z-2)) by grind] at hq
    have h' : 2*μ+4+(s-1)*(6-s) ≤ (2+A)+min (4*s-2) (10+4*A) := by omega
    have h1 := Nat.mul_le_mul_right (6-s) (show 2 ≤ s-1 by omega)
    by_cases h12 : s ≤ 4
    · omega
    have h2 := Nat.mul_le_mul_right (6-s) (show 4 ≤ s-1 by omega)
    omega
  have hh := Nat.mul_le_mul_left (2+A) (show 2*(z-1) ≤ s-4+t by unfold t; omega)
  have hq := Nat.mul_le_mul_right t (show 2+A ≤ 2*(s-1) by omega)
  have ht : 4*μ ≤ 2*s+4+A*(s+4) := by
    have h1 := congrArg ((2+A)*·) (show s-4+4=s by omega)
    rw [Nat.mul_add] at hh
    rw [Nat.mul_left_comm] at hh
    rw [Nat.mul_assoc] at hq
    grind
  by_cases hn : A ≤ 1
  · have := Nat.mul_le_mul_right (s+4) hn
    omega
  have hi := Nat.mul_le_mul_right (3*s-6) (show 2 ≤ A by omega)
  have hu := congrArg (A*·) (show 3*s-6+6=3*s by omega)
  have hv := congrArg (A*·) (show 2*s-1+1=2*s by omega)
  grind

end
end MixedForest
