import MixedForest.HostPay

/-! # Polynomial comparison at the five low-contact endpoints -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

def firstLine (c d W h : Nat) :=
  8*d+(4+h)*W < 8*d*(2*c+d)+32

def secondLine (c d W h : Nat) :=
  8*d+4*c+(c+h)*W < 8*d*(2*c+d)+16+2*c*c

def middleLine (c d W y z : Nat) :=
  72*d+2*y*y+18*(c+1)*(c+1)+3*z*W < 72*d*(2*c+d)+288+18*c*y

def bandCost (d : Nat) := if d=1 then 2 else 2*(d+1)

structure FiveTests (q b d c W : Nat) : Prop where
  first : firstLine c d W (bandCost d)
  second : secondLine c d W (bandCost d)
  third : middleLine c d W (3*c+6*(d+1)) (3*c+6*(d+1)+6)
  fourth : 2≤d ∨ 3*q≤b → middleLine c d W (4*c) (4*c+6)
  fifth : 2≤d ∨ 3*q≤b → middleLine c d W (4*c+12) (4*c+12)

theorem oneSigns {l : Nat} (hq : 7≤q) (hb : 2*q≤b) (hl : l+1=2*b+q+2) :
    FiveTests q b 1 l (plusWidth q b 1) := by
  have hh : l=2*b+q+1 := by omega
  subst l
  unfold plusWidth
  constructor
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show bandCost 1=2 by rfl]
    unfold firstLine;grind
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show bandCost 1=2 by rfl]
    unfold secondLine;grind
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    unfold middleLine;grind
  · intro h
    have hb : 3*q≤b := by omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    unfold middleLine;grind
  · intro h
    have hb : 3*q≤b := by omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    unfold middleLine;grind

theorem manySigns {l : Nat} (hq : 7≤q) (hb : 2*q≤b)
    (hd : 2≤d) (hd' : d≤q) (hl : l+d=2*b+q+2) :
    FiveTests q b d l (plusWidth q b d) := by
  have hr : bandCost d=2*(d+1) := by unfold bandCost;split <;>omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hw := Nat.mul_le_mul_left w (show w≤5+v by omega)
  have hs (a : Nat) : l*a+w*a=(35+5*v+2*u)*a := by
    rw [←Nat.add_mul];congr 1;omega
  have h₁ := hs l;have h₂ := hs u;have h₃ := hs v;have h₄ := hs w
  unfold plusWidth
  constructor
  · rw [hr];unfold firstLine;grind
  · rw [hr];unfold secondLine;grind
  · unfold middleLine;grind
  · intro _;unfold middleLine;grind
  intro _;unfold middleLine;grind


theorem bend {a b c d e x l u : Nat}
    (hl : a*l*l+b*l+c<d+e*l) (hu : a*u*u+b*u+c<d+e*u)
    (hx : l≤x) (hx' : x≤u) : a*x*x+b*x+c<d+e*x := by
  by_cases h : a*(x+u)+b≤e
  · have ht : a*(x+l)+b≤e := Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show x+l≤x+u by omega)) _) h
    have := Nat.mul_le_mul_right (x-l) ht
    have h₁ := congrArg (·*(a*(x+l)+b)) (Nat.sub_add_cancel hx)
    have h₂ := congrArg (·*e) (Nat.sub_add_cancel hx)
    grind
  have := Nat.mul_le_mul_right (u-x) (Nat.le_of_not_ge h)
  have h₁ := congrArg (·*(a*(x+u)+b)) (Nat.sub_add_cancel hx')
  have h₂ := congrArg (·*e) (Nat.sub_add_cancel hx')
  grind

theorem betweenLines {c d W l u x a b : Nat}
    (hl : middleLine c d W l (a*l+b)) (hu : middleLine c d W u (a*u+b))
    (hx : l≤x) (hx' : x≤u) : middleLine c d W x (a*x+b) := by
  unfold middleLine at *
  have h := bend (a:=2) (b:=3*a*W) (c:=72*d+18*(c+1)*(c+1)+3*b*W)
    (d:=72*d*(2*c+d)+288) (e:=18*c) (by grind) (by grind) hx hx'
  grind

theorem middleOfLow {c d W h : Nat} (hl : secondLine c d W h) :
    middleLine c d W (3*c) (3*(c+h)) := by
  unfold middleLine;unfold secondLine at hl;grind

theorem middleLine.weaken {c d W y z z' : Nat} (h : middleLine c d W y z) (hz : z'≤z) :
    middleLine c d W y z' := by
  have := Nat.mul_le_mul_right W hz;unfold middleLine at *;grind


theorem FiveTests.low {c W p μ : Nat} (h : FiveTests q b d c W)
    (hc : 4≤W) (hm : 4*p≤c) (hp : 2≤p → p*c≤2*μ+2*p+2) :
    8*d+(4*max p 1+bandCost d)*W < 8*d*(2*c+d)+16*μ+32 := by
  have h₀ := h.first
  unfold firstLine at h₀
  by_cases ht : p≤1
  · rw [Nat.max_eq_right ht,Nat.mul_one];omega
  rw [Nat.max_eq_left (by omega)]
  have := hp (by omega)
  have h₁ := h.second
  unfold secondLine at h₁
  by_cases hr : W+4≤2*c
  · have := Nat.mul_le_mul_left (4*p) hr
    grind
  have := Nat.mul_le_mul_right (c-4*p) (show 2*c≤W+4 by omega)
  have := congrArg (·*c) (Nat.sub_add_cancel hm)
  have := congrArg (·*W) (Nat.sub_add_cancel hm)
  grind

theorem FiveTests.middle {c W p : Nat} (h : FiveTests q b d c W)
    (hd : 1≤d) (hp : c<4*p) (hp' : 4*p≤c+2*(d+1)) :
    middleLine c d W (12*p) (3*(if d=1 then 4*p+2 else max (c+2*(d+1)) (4*p+2))) := by
  have h₀ := middleOfLow h.second
  have h₁ := h.third
  have h₂ : middleLine c d W (12*p) (3*(4*p+2)) := by
    rw [show 3*(4*p+2)=1*(12*p)+6 by omega]
    apply betweenLines (l:=3*c) (u:=3*c+6*(d+1)) _ _ (by omega) (by omega)
    · apply h₀.weaken;unfold bandCost;split <;>omega
    exact h₁.weaken (by omega)
  by_cases hd' : d=1
  · rw [ite_eq_left hd'];exact h₂
  by_cases hz : c+2*(d+1)≤4*p+2
  · rw [ite_eq_right hd',Nat.max_eq_right hz];exact h₂
  rw [ite_eq_right hd',Nat.max_eq_left (by omega)]
  rw [show 3*(c+2*(d+1))=0*(12*p)+3*(c+2*(d+1)) by omega]
  apply betweenLines (l:=3*c) (u:=3*c+6*(d+1)) _ _ (by omega) (by omega)
  · apply h₀.weaken;unfold bandCost;split <;>omega
  exact h₁.weaken (by omega)


theorem FiveTests.far {c W p : Nat} (h : FiveTests q b d c W)
    (hd : 2≤d ∨ 3*q≤b) (hp : c+2*(d+1)<4*p) (hp' : 3*p≤c+3) :
    middleLine c d W (12*p) (3*(if c<3*p then 4*p else 4*p+2)) := by
  have h₀ := h.fourth hd
  by_cases he : c<3*p
  · rw [ite_eq_left he,show 3*(4*p)=1*(12*p)+0 by omega]
    exact betweenLines (l:=4*c) (u:=4*c+12) (h₀.weaken (by omega))
      ((h.fifth hd).weaken (by omega)) (by omega) (by omega)
  rw [ite_eq_right he,show 3*(4*p+2)=1*(12*p)+6 by omega]
  exact betweenLines (l:=3*c+6*(d+1)) (u:=4*c) (h.third.weaken (by omega))
    (h₀.weaken (by omega)) (by omega) (by omega)

theorem fiveSigns {l : Nat} (hq : 7≤q) (hb : 2*q≤b)
    (hd : 1≤d) (hd' : d≤q) (hl : l+d=2*b+q+2) :
    FiveTests q b d l (plusWidth q b d) := by
  by_cases hx : d=1
  · subst d;exact oneSigns hq hb hl
  exact manySigns hq hb (by omega) hd' hl

end
end MixedForest
