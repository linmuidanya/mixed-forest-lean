import MixedForest.PairShape

/-! # Both palette bounds on a minimum-price residual graph -/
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


/-- The reserve pair is a component of the original forest. The residual
graph retains all other representative colors not incident with the pair. -/
def reserveMargin (q η : Nat) := if q=2 then 1+η else 2*q-1+η
def firstTax (q w : Nat) := if q=2 ∧ w=2 then 1 else 0

structure EdgeResidual (c : Coloring n) (F : List Nat) (q b η w : Nat)
    (R : Graph n) (u v : Fin n) : Prop where
  mixed : IsMixed F
  pair : 2∈F
  odds : oddCount F=q
  budget : matchingBudget F=b+2
  flag : soleExtra F=η
  orders : F.sum=2*b+q+4
  width : n=2*b+q+3+w
  spare : 2≤w
  range : 2≤q ∧ q≤4
  lower : q≤b
  stronger : 3≤q → 2*q≤b+1
  special : b=2 → η=1 ∧ F.Perm [2,5,3]
  avoid : ¬HasRainbowCopy c F
  host : edgeBand F n
  colors : mixedValue n F<UsesColors c
  res : Merged c R u v
  floor : splitValue (card (free u v)) b+reserveMargin q η≤countIn R (free u v)
  second : chooseTwo (2*b+q+1)+1 ≤ countIn R (free u v)+2*b+firstTax q w

theorem edgePalette (h₂ : 2∈F) (hn : F.sum<n) (hb : matchingBudget F=b+2)
    (he : soleExtra F=η) (hc : mixedValue n F<UsesColors c) :
    chooseTwo (F.sum-3)+2≤UsesColors c ∧ splitValue n b+2+η≤UsesColors c := by
  rw [mixedValue_general (.inr hn), hb, Nat.add_sub_cancel,
    show F.contains 2=true by simp [h₂], ite_eq_left rfl,Nat.sub_sub] at hc
  unfold soleExtra at he
  rw [show (2:Nat)+1=3 by rfl,he] at hc
  omega

theorem twinGap (hb : 2≤b) (he : η≤1) :
    splitValue (2*b+7) b+η+1 ≤ chooseTwo (2*b+3) := by
  have h := splitExact (b:=b) (n:=2*b+7) (by omega)
  have := twiceChoose (b+1)
  have := twiceChoose (2*b+3)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  grind

theorem twinResidual (h : IsMixed F) (h₂ : 2∈F) (hq : oddCount F=2)
    (he : evenCount F≤2) (hn : F.sum<n)
    (hp : antiRamsey (n-1) F=mixedValue (n-1) F)
    (hc : mixedValue n F<UsesColors c) (hno : ¬HasRainbowCopy c F) :
    ∃ b η w R u v, EdgeResidual c F 2 b η w R u v := by
  have he' : antiRamsey n F≠mixedValue n F := by
    intro hh;have := arBound.mp (Nat.le_of_eq hh) _ hno;omega
  have hi : 5*F.sum<4*n+14 := by
    apply Nat.lt_of_not_ge;intro hi
    apply he';apply initialClassification h (by omega)
    unfold initialPrice
    have := sum_eq_twice_budget_add_oddCount F
    split <;> omega
  have hlarge : ¬(∀ i∈F, i≤3) := fun hs => he' (shortClassification h hs (by omega))
  obtain ⟨a,t,d,ht,ha,hF⟩ := twoOddShape h h₂ hq he
  have hv : 2≤a ∨ 2≤d := by
    apply Classical.byContradiction;intro hl
    apply hlarge;intro i hi
    have hh := hF.mem_iff.mp hi
    simp only [twinOrders,evenSpare,List.mem_cons] at hh
    split at hh <;> simp at hh <;> omega
  let b := matchingBudget F-2
  let η := soleExtra F
  let w := n+1-F.sum
  have hη : η≤1 := by unfold η soleExtra;split <;> omega
  obtain ⟨hs,hm,_,hflag⟩ := twinParams hF
  have hb : matchingBudget F=b+2 := (Nat.sub_add_cancel h.sizes.1).symm
  have hh : 2≤b := by omega
  have hu : F.sum=2*b+6 := by omega
  have hw : n=2*b+5+w := by unfold w;omega
  have hx : 2≤w := by omega
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  obtain ⟨hd,hl⟩ := twoOddPrice h h₂ hq he hn hi hc hno hr.toReserved
  obtain ⟨hc₁,hc₂⟩ := edgePalette h₂ hn hb (show soleExtra F=η from rfl) hc
  rw [show F.sum-3=2*b+3 by omega] at hc₁
  have hg := twinGap hh hη
  have hs₁ := splitStep (show b<n by omega)
  have hs₂ := splitStep (show b<n-1 by omega)
  have h₀ : matchingBudget F-2=b := rfl
  rw [h₀] at hd hl
  have hband : edgeBand F n := by
    change splitValue (n-1) b+η<chooseTwo (F.sum-3)
    rw [show F.sum-3=2*b+3 by omega]
    by_cases hw' : w=2
    · rw [show n-1=2*b+6 by omega];rw [show n-1=2*b+6 by omega] at hs₂
      have hh' := splitStep (show b<2*b+7 by omega)
      rw [show 2*b+7-1=2*b+6 by omega] at hh';omega
    rw [hp,mixedValue_general (.inr (by omega)),show F.contains 2=true by simp [h₂],
      ite_eq_left rfl,show F.sum-2-1=2*b+3 by omega,h₀,show
        (if evenCount F=1 then 1 else 0)=η from rfl] at hl
    omega
  refine ⟨b,η,w,R,u,v,h,h₂,hq,hb,rfl,hu,hw,hx,by omega,hh,by omega,?_,
    hno,hband,hc,hr,?_,?_⟩
  · intro h₀
    have hd₀ : d=0 := by omega
    exact ⟨hflag.mpr hd₀,by rwa [show ([2,5,3]:List Nat)=twinOrders a t d by
      rw [show a=2 by omega,show t=1 by omega,hd₀];rfl]⟩
  · have hh' := free_card (adjNe hr.pair)
    rw [show card (free u v)=n-1-1 by omega,reserveMargin,ite_eq_left rfl]
    by_cases he' : n=F.sum+1
    · rw [ite_eq_left he'] at hd
      rw [←show n=2*b+7 by omega] at hg
      omega
    rw [ite_eq_right he'] at hd;omega
  · unfold firstTax
    change chooseTwo (2*b+3)+1≤_
    split at hd <;> split <;> omega

namespace EdgeResidual
variable (h : EdgeResidual c F q b η w R u v)
include h

theorem params : (η=0 ∨ η=1) ∧ 2≤q ∧ q≤4 ∧ q≤b ∧ 2≤w ∧
    F.sum=2*b+q+4 ∧ n=2*b+q+3+w ∧ card (free u v)=2*b+q+1+w := by
  have := free_card (adjNe h.res.pair)
  have := h.orders;have := h.width
  refine ⟨?_,h.range.1,h.range.2,h.lower,h.spare,h.orders,h.width,by omega⟩
  rw [←h.flag];unfold soleExtra;split <;> omega

theorem ceiling :
    2*b*w+2*η+3*b < b*b+2*q*b+q*(q+1)+2*b := by
  have := h.params
  have hh := h.host
  unfold edgeBand at hh
  rw [h.budget,Nat.add_sub_cancel,h.flag,show F.sum-3=2*b+q+1 by omega] at hh
  have hl := splitExact (show b≤n-1 by omega)
  rw [show n-1=2*b+q+2+w by omega] at hl hh
  have := twiceChoose (2*b+q+1)
  have := twiceChoose (b+1)
  grind

theorem avoidsPath : ¬hasPath R (free u v) (2*b+q+2) :=
  fun hp => h.avoid (pathAndPair h.res.full h.res.pair h.pair hp (by have := h.orders;omega))
end EdgeResidual

end
end MixedForest
