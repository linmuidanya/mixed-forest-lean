import MixedForest.BlockPrice

/-! # An integral comparison at the two palette prices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


variable {E L K i j : Nat}

theorem bottomEnds (hq : 1≤q) (hb : 2*q≤b) (hb' : 3≤b) :
    5*q*q + 28*q+15 < 14*b*q+10*b ∧
    10*q*q+69*q+55 < 10*b*b+15*b*q+5*b := by
  by_cases hh : q=1
  · subst q
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb'
    have := Nat.zero_le (z*z)
    grind
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤q by omega)
  have := Nat.zero_le (x*x)
  have := Nat.zero_le (x*y)
  have := Nat.zero_le (y*y)
  grind

theorem shortArcNumber (hq : 1≤q) (hb : 2*q≤b) (hb' : 3≤b)
    (hl : q+1≤d) (hu : 2*d≤b+2*q+3) :
    8*d*d+5*d+4*b+10*q+2 < (14*b+3*q)*d := by
  obtain ⟨h₁,h₂⟩ := bottomEnds hq hb hb'
  by_cases h : 8*(q+1)+8*d+5≤14*b+3*q
  · have hu := Nat.mul_le_mul_right (d-(q+1)) h
    have he := Nat.sub_add_cancel hl
    generalize d-(q+1)=x at *
    subst d
    grind
  have hs : 14*b+3*q≤8*d+4*(b+2*q+3)+5 := by omega
  have ht := Nat.mul_le_mul_right (b+2*q+3-2*d) hs
  have he := Nat.sub_add_cancel hu
  generalize b+2*q+3-2*d=x at *
  have hr := congrArg (·*b) he
  have hr' := congrArg (·*q) he
  have hs' := congrArg (·*d) he
  grind

theorem paletteSlope (hb : 2≤b) (hn : 2*b+5≤n)
    (he : splitValue n b+2≤E) (hc : 2*E+i≤i*n) : 3*b<2*i := by
  have ht := splitExact (n:=n) (b:=b) (by omega)
  have hu := twiceChoose (b+1)
  apply Nat.lt_of_not_ge; intro hs
  have hh := Nat.mul_le_mul_right (n-1) hs
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at hh
  have hk := Nat.mul_le_mul_left b hn
  have hi := Nat.mul_le_mul_left i (show 1≤n by omega)
  have hy := Nat.mul_le_mul_left b (show 1≤n by omega)
  grind

theorem crossingSlack (hb : 2*q≤b) (he : η=1 ∨ 2*q+2≤b) :
    2*(q+2)*(q+1)≤b*(q+3)+4*η := by
  rcases he with h|h
  · have := Nat.mul_le_mul_right (q+3) hb
    grind
  have := Nat.mul_le_mul_right (q+3) h
  grind


theorem pricePast (he : η=1 ∨ 2*q+2≤b) (hb : 2*q≤b)
    (hK : K=2*b+q+2) (hN : K≤n)
    (h₁ : chooseTwo K+2≤E) (h₂ : splitValue n b+2+η≤E)
    (hd : d+2≤2*b) :
    4*(d+2)*(n-K) + 8*chooseTwo K + 16 ≤
      (d+2)*(2*b+5*q+9) + 8*E := by
  have hs := crossingSlack hb he
  have hu := twiceChoose K
  have hv := twiceChoose (b+1)
  have hx := splitExact (b:=b) (n:=n) (by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left]
  by_cases hh : 4*w≤2*b+5*q+9
  · have := Nat.mul_le_mul_left (d+2) hh
    grind
  have hp := Nat.mul_le_mul_right (4*w-(2*b+5*q+9)) hd
  have hh' := Nat.sub_add_cancel (show 2*b+5*q+9≤4*w by omega)
  generalize 4*w-(2*b+5*q+9)=x at *
  have hbx := congrArg (b*·) hh'
  have hdx := congrArg (d*·) hh'
  subst K
  grind

theorem bottomStrict (hq : 1≤q) (hb : 2*q≤b) (hb' : 3≤b)
    (he : η=1 ∨ 2*q+2≤b) (hK : K=2*b+q+2) (hN : K≤n)
    (h₁ : chooseTwo K+2≤E) (h₂ : splitValue n b+2+η≤E)
    (hc : 3*b<2*i) (hl : i≤2*b+1) :
    2*chooseTwo i+(K-i+2)*(n-i)<2*E := by
  let d := K-i
  have hdi : i+d=K := by unfold d;omega
  have hs := shortArcNumber hq hb hb' (show q+1≤d by omega) (by omega)
  have hp := pricePast he hb hK hN h₁ h₂ (show d+2≤2*b by omega)
  have hh := twiceChoose i
  have hg := twiceChoose K
  rw [show K-i=d by rfl,show n-i=(n-K)+d by omega]
  rw [←hdi] at hg
  have hu := congrArg (d*·) (show i+d=2*b+q+2 by omega)
  grind

end
end MixedForest
