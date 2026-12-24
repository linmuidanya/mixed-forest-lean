import MixedForest.PeelEnds

/-! # The residual arithmetic outside the endpoint j = 0 -/
namespace MixedForest
open EvenForest Classical
noncomputable section
open EvenForest.CycleBound

variable {q b η k w ξ h u j t m D μ E : Nat}


theorem widthInt (hq : 5≤q) (hb : 2*q≤b+1) (he : η≤1)
    (hw : 5≤w) (hx : 2*b*(w-1)<edgeWidth q b η) :
    2*w+2≤b+3*q := by
  have h := edgeWidth_eq (b:=b) hq he
  have hl := Nat.mul_le_mul_left q (show q+1≤b by omega)
  rw [Nat.mul_sub,Nat.mul_one] at hx
  have hu : 2*b≤2*b*w := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : b*(2*w+1)<b*(b+3*q) := by grind
  have := Nat.lt_of_mul_lt_mul_left h₁;omega

/-- Common data of the main component. Its order is h+m. Outside it
there are t vertices supporting E edges. D counts colors lost at the
actual reserve, and μ is measured on the uncompleted graph. -/
structure CoreDebit (q b η k w ξ h u j t m D μ E : Nat) : Prop where
  many : 5≤q
  budget : 2*q≤b+1
  flag : η≤1
  order : k=2*b+q+1
  width : 5≤w
  before : 2*b*(w-1)<edgeWidth q b η
  priced : 2*b*w≤edgeWidth q b η+2*ξ
  upper : D*w≤(2*(b+1-q)+1)*w+6*(q-1)
  main : h+j=k
  total : t+m=w+j
  retain : b+q+1+retainR q≤u
  size : u≤h
  kept : chooseTwo k+2+ξ+μ ≤ chooseTwo h+j*m+D+E
  far : 2*E+u*t≤(k+1)*t
  near : 2*(h-1)*E ≤ ((j+1)*(h-1)+2*(μ+1))*t
  firstDrop : 0<m → D≤2*j+3 ∧ 0<j
  priceOutside : D*t≤4*E+3*t

namespace CoreDebit
variable (a : CoreDebit q b η k w ξ h u j t m D μ E)
include a

theorem room : 10≤k-w ∧ w+1≤u ∧ 1<h ∧ j+retainR q≤b ∧ 24≤k := by
  have := widthInt a.many a.budget a.flag a.width a.before
  have := a.budget;have := a.many;have := a.order;have := a.retain
  have := a.main;have := a.size;omega

theorem highIndex (hj : 2≤j) : False := by
  have ⟨_,h₀,h₁,hl,_⟩ := a.room
  have h₃ := a.main
  have h₄ := a.total
  have hc : E≤j*t+μ+1 := by
    by_cases ht : t≤h-1
    · have hn := Nat.le_trans a.near
        (Nat.mul_le_mul_right t (show (j+1)*(h-1)+2*(μ+1)≤2*j*(h-1)+2*(μ+1) from
          Nat.add_le_add_right (Nat.mul_le_mul_right (h-1) (show j+1≤2*j by omega)) _))
      have hu := Nat.mul_le_mul_left (2*(μ+1)) ht
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*(h-1) by omega)
      grind
    have := a.far
    have := Nat.mul_le_mul_right t (show k+1≤2*j+u by omega)
    grind
  have h₆ := Nat.le_of_eq (congrArg (j*·) h₄)
  have := a.kept
  have := strictDebit a.many a.budget (by have := a.budget;omega : b+1-q+q=b+1) hj hl
    a.width a.flag a.priced a.upper a.order a.main
  grind

theorem middleIndex (hj : j=1) : False := by
  subst j
  have ⟨h₀,_,h₁,_,_⟩ := a.room
  have h₂ := a.main
  have h₃ := a.total
  have h₄ := a.kept
  have hn := a.near
  have h₅ : E+D≤t+7+(μ+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<h-1 by omega)
    have hL := Nat.mul_le_mul_left (μ+1) (show t+4≤h-1 by omega)
    by_cases hm : 0<m
    · have := Nat.mul_le_mul_left (h-1) (a.firstDrop hm).1
      grind
    have ht : 0<t := by have := a.width;omega
    have hD : D*(h-1)≤7*(h-1)+4*(μ+1) := by
      have := Nat.mul_le_mul_left (h-1) a.priceOutside
      have := Nat.mul_le_mul_left 2 hn
      apply Nat.le_of_mul_le_mul_right _ ht
      grind
    grind
  have he : chooseTwo k=chooseTwo h+h := by
    rw [←h₂];have := twiceChoose h;have := twiceChoose (h+1);grind
  omega

theorem finalIndex : j=0 ∧ h=k ∧ m=0 ∧ t=w := by
  have hj : j=0 := by
    have : ¬2≤j := a.highIndex;have : ¬j=1 := a.middleIndex;omega
  have : ¬0<m := fun h => (Nat.ne_of_gt (a.firstDrop h).2) hj
  have := a.total;have := a.main;omega

end CoreDebit

end
end MixedForest
