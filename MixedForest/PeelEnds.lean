import MixedForest.JoinPrice

/-! # Interpolation at the endpoints of the second peeling index -/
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


variable {h r₀ j₀ s : Nat}

theorem minimumEnds (ha : r≤h) (hb : h≤t)
    (h₁ : E+a*r+b*r*r<d*r)
    (h₂ : E+a*t+b*t*t<d*t) : E+a*h+b*h*h<d*h := by
  by_cases hx : a+b*(h+r) ≤ d
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ha
    have := Nat.mul_le_mul_right i hx
    subst h;grind
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hb
  have hl : d≤a+b*(h+t) := by
    have := Nat.mul_le_mul_left b (show h+r≤h+t by omega)
    omega
  have := Nat.mul_le_mul_right i hl
  subst t;grind

theorem upperPeelEnd (hq : 5≤q) (hb : 2*q≤b+1) (hd : D+q=b+1)
    (hr : r=retainR q) (hu : t+r=b) :
    b*(4*D+6)+q*(q+1)*t+3*b*t*t<b*(3*b+4)*t := by
  by_cases hq' : q=5
  · subst q
    have hl : r=1 := hr
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 9≤b by omega)
    simp only [show t=8+x by omega,show D=5+x by omega,hx]
    grind
  unfold retainR at hr
  have hc : 6*r≥q := by omega
  have he : 2*r+q+3≤2*b := by omega
  let A := 6*b-q
  have ht : 6*t≤A := by unfold A;omega
  have hA : A+q=6*b := by unfold A;omega
  have hh : 36*(b*(4*D+6)) + q*(q+1)*(6*A)+3*b*A*A < b*(3*b+4)*(6*A) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 6≤q by omega)
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 11+2*i≤b by omega)
    simp only [show A=60+11*i+6*v by omega,show D=6+i+v by omega,hi,hv]
    grind
  have hv : 6*b*(3*b+4) ≤6*q*(q+1)+3*b*(A+6*t) := by
    have := Nat.mul_le_mul_left b (show 18*b+24≤3*(A+6*t) by omega)
    grind
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ht
  have := Nat.mul_le_mul_left i hv
  rw [hi] at hh this
  grind

theorem lowerPeelEnd (hq : 5≤q) (hb : 2*q≤b+1) (hd : D+q=b+1) :
    b*(4*D+6)+q*(q+1)*2+3*b*2*2<b*(3*b+4)*2 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 9+2*i≤b by omega)
  rw [show D=5+i+v by omega,hi,hv]
  grind

theorem peelMiddle (hq : 5≤q) (hb : 2*q≤b+1) (hd : D+q=b+1)
    (hj : 2≤j₀) (hu : j₀+retainR q≤b) :
    b*(4*D+6)+q*(q+1)*j₀+3*b*j₀*j₀<b*(3*b+4)*j₀ := by
  exact minimumEnds hj (show j₀≤b-retainR q by omega) (lowerPeelEnd hq hb hd)
    (upperPeelEnd hq hb hd rfl (by omega))


theorem widthPair (hq : 5≤q) (hb : 2*q≤b+1) (he : η≤1) :
    4*(q-1)*b≤edgeWidth q b η := by
  have h := edgeWidth_eq (b:=b) hq he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 9+2*i≤b by omega)
  rw [show 5+i-1=4+i by omega]
  grind

theorem endCompensate {j₀ : Nat} (hw : 5≤w) (hj : 2≤j₀)
    (he : 4*t*b≤E) (hx : 2*b*w≤E+2*ξ) :
    (2*j₀*b*w)*w + 12*b*t ≤ (j₀*(E+2*ξ)+6*b)*w := by
  by_cases hw' : 2*t≤w
  · have := Nat.mul_le_mul_left (j₀*w) hx
    have := Nat.mul_le_mul_left (6*b) hw'
    grind
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show w≤2*t by omega)
  have he' : 2*b*(w+i)≤E := by rw [←hi];grind
  have := Nat.mul_le_mul_left (j₀*w) he'
  have := congrArg (6*b*·) hi
  subst j₀ w
  grind


/-- This form uses the actual integral prices and the actual cost D
of the reserve. The quantities w and j never need rounding. -/
theorem strictDebit {j : Nat} (hq : 5≤q) (hb : 2*q≤b+1) (hd : D+q=b+1)
    (hj : 2≤j) (hu : j+retainR q≤b) (hw : 5≤w)
    (he : η≤1) (hx : 2*b*w≤edgeWidth q b η+2*ξ)
    (hr : r*w≤(2*D+1)*w+6*(q-1)) (hk : k=2*b+q+1)
    (ht : h+j=k) :
    chooseTwo h+j*(w+j)+1+r < chooseTwo k+2+ξ := by
  have hP := peelMiddle hq hb hd hj hu
  have hX := edgeWidth_eq (b:=b) hq he
  have hc := endCompensate hw hj (widthPair hq hb he) hx
  have ha := Nat.mul_le_mul_left (2*b) hr
  have hs : 2*j*b*w+2*b*r ≤ j*(edgeWidth q b η+2*ξ)+6*b+2*b*(2*D+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<w by omega)
    grind
  have ht' := twiceChoose h
  have hk' := twiceChoose k
  have hl := congrArg (j*·) hX
  have hn := Nat.mul_le_mul_left ξ (show j≤b by omega)
  have he' : 2*chooseTwo h+j*(2*k) = 2*chooseTwo k+j*j+j := by
    rw [←ht] at hk' ⊢;grind
  have hy := congrArg (b*·) he'
  have hv := congrArg (b*j*·) hk
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  grind

end
end MixedForest
