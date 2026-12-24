import MixedForest.TipSum

/-! # The two competing terminal deficit bounds -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}


variable {h l a₀ u₀ v₀ e₀ : Nat}

theorem noStubPrice (hq : 2≤q) (hl : q≤ℓ) (hm : 2*q+ℓ≤m)
    (hu : u₀≤2*q) (ha : a+1≤u₀) (hf : 2*q+2*l+1≤u₀+a)
    (hp : a*(m-l)+(u₀-(a+1))*((r-l)*a)≤D)
    (hd : D<q*(m-ℓ+1)) (hr : D<m+(2*q-2)*r) : False := by
  have ht : l<q := by omega
  by_cases hh : q≤a
  · have := Nat.mul_le_mul hh (show m-ℓ+1≤m-l by omega)
    omega
  have hx : m+(2*q-2)*l ≤ a*(m-l) := by
    have h₀ := Nat.mul_le_mul_left m (show 2*l+1≤a by omega)
    have h₁ := Nat.mul_le_mul_right l (show a+(2*q-2)≤2*m by omega)
    have h₂ := congrArg (a*·) (show m-l+l=m by omega)
    grind
  have hy : 2*q-2≤a*(u₀-(a+1)) := by
    have h : 2*q-2≤a*(2*(q-a)) := by
      have h₁ : a≤a*(q-a) := Nat.le_mul_of_pos_right a (by omega)
      have h₂ := Nat.mul_le_mul (show 1≤a by omega) (show q-a-1≤q-a-1 by omega)
      have h₃ := congrArg (a*·) (show q-a-1+1=q-a by omega)
      grind
    exact Nat.le_trans h (Nat.mul_le_mul_left a (by omega))
  have := Nat.mul_le_mul_left (r-l) hy
  have := Nat.mul_le_mul_left (2*q-2) (show r≤l+(r-l) by omega)
  grind

theorem stubAggregate (hL : 2*l+h+1+2*e₀≤u₀+a) (ha : a+1≤u₀)
    (hu : u₀≤2*q) (hl : l≤m)
    (hp : u₀*(m-l)+(2*q-u₀)*v₀≤D+(u₀-a)*(v₀+h)) :
    u₀*(m+1)+a*a+u₀*l+(2*q+a)*v₀+2*e₀*(u₀-a)
      ≤ D+u₀*u₀+a+2*a*l+2*u₀*v₀ := by
  have := Nat.mul_le_mul_left (u₀-a) hL
  have := congrArg (u₀*·) (show m-l+l=m by omega)
  have := congrArg (·*v₀) (show 2*q-u₀+u₀=2*q by omega)
  have := congrArg (·*(u₀+a+h+2*l+1+v₀)) (show u₀-a+a=u₀ by omega)
  have hs (z : Nat) : (u₀-a)*z+a*z=u₀*z := by rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have := hs a;have := hs u₀; have := hs h; have := hs l; have := hs v₀
  grind

theorem stubLoad (hL : 2*l+1≤u₀+a) (ha : a+1≤u₀) :
    a+2*a*l≤a*a+u₀*l := by
  by_cases hh : 2*a≤u₀
  · have := Nat.mul_le_mul_right l hh
    have := Nat.le_mul_self a
    grind
  have := Nat.mul_le_mul_left (2*a-u₀) hL
  have := Nat.mul_le_mul_left u₀ ha
  have hs (z : Nat) : (2*a-u₀)*z+u₀*z=(2*a)*z := by rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have := hs l;have := hs a;have := hs u₀
  grind

end
end MixedForest
