import MixedForest.FourFree

/-! # The longest internal cycle without an edge or triple -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


def atLeastFour (F : List Nat) := ∀ i∈F, 4≤i

theorem fourBudget (h : atLeastFour F) : 2*F.length≤matchingBudget F := by
  induction F with
  | nil => simp
  | cons x F ih =>
    have := h x (by simp)
    have := ih (fun i hi => h _ (by simp [hi]))
    rw [matchingBudget,List.length_cons];omega

/-- The variables b and q refer to the original order list, even before
concatenating the additional even groups. -/
structure NoPairCase (c : Coloring n) (F : List Nat) (q b η : Nat) : Prop where
  mixed : IsMixed F
  fits : F.sum≤n
  sizes : atLeastFour F
  odds : oddCount F=q
  budget : matchingBudget F=b+2
  flag : soleExtra F=η
  threshold : inBand F n
  avoids : ¬HasRainbowCopy c F
  colors : mixedValue n F<UsesColors c

theorem Critical.noPairCase (h : Critical F n) (he : 2∉F) :
    ∃ c : Coloring n, NoPairCase c F (oddCount F) (matchingBudget F-2) (soleExtra F) := by
  obtain ⟨c,hno,hk⟩ := h.exampleColor
  obtain ⟨h₃,hb⟩ := h.noEdge he
  refine ⟨c,h.mixed,h.fits,?_,rfl,(Nat.sub_add_cancel h.mixed.sizes.1).symm,rfl,hb,hno,hk⟩
  intro i hi
  have := h.mixed.1 i hi
  have : i≠2 := fun hx => he (hx ▸ hi)
  have : i≠3 := fun hx => h₃ (hx ▸ hi)
  omega

namespace NoPairCase

variable (a₀ : NoPairCase c F q b η)
include a₀

theorem params : 1≤q ∧ 2*q≤b ∧ (η=1 ∨ η=0 ∧ 2*q+2≤b) ∧
    F.sum=2*b+q+4 ∧ F.sum≤n := by
  have := count_components F
  have := count_odd_pos.mpr a₀.mixed.2.1
  have := count_even_pos.mpr a₀.mixed.2.2
  have := sum_eq_twice_budget_add_oddCount F
  have := fourBudget a₀.sizes
  have := a₀.budget
  have := a₀.odds
  have := a₀.fits
  have hp := a₀.flag
  unfold soleExtra at hp
  split at hp <;> omega

theorem palette :
    chooseTwo (2*b+q+2)+2≤UsesColors c ∧ splitValue n b+2+η≤UsesColors c ∧
    splitValue (n-1) b+η<chooseTwo (2*b+q+2) := by
  have he : 2∉F := fun h => by have := a₀.sizes 2 h;omega
  have hp := a₀.colors
  have ht := a₀.threshold
  have hN := a₀.params.2.2.2.1
  rw [mixedValue_general (.inl he)] at hp
  simp only [show F.contains 2=false by simp [he],Bool.false_eq_true,↓reduceIte,
    Nat.sub_zero,show F.sum-2=2*b+q+2 by omega,a₀.budget,Nat.add_sub_cancel] at hp
  unfold inBand at ht
  rw [a₀.flag,a₀.budget,Nat.add_sub_cancel,show F.sum-2=2*b+q+2 by omega] at ht
  have hf := a₀.flag
  unfold soleExtra at hf
  omega

theorem hasCycleInternal (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length) :
    ∃ C, longestCycle G (allV n) C := by
  obtain ⟨hq,hb,he,hN,hn⟩ := a₀.params
  obtain ⟨-,hk,-⟩ := a₀.palette
  have ha := splitMono (show 2≤b by omega) (show b≤n by omega)
  have hh := splitExact (b:=2) (n:=n) (by omega)
  rw [show chooseTwo (2+1)=3 by decide] at hh
  obtain ⟨C,hC,-⟩ := cycleCost hi hf (by omega) (by omega)
  exact ⟨C,hC⟩

theorem twoBudgetForm (hb : b=2) : F.Perm [5,4] ∧ n≤12 ∧ η=1 ∧ q=1 := by
  obtain ⟨hq,hl,he,hn,-⟩ := a₀.params
  have ht := a₀.palette.2.2
  have hk := splitExact (n:=n-1) (b:=2) (by have := a₀.fits;omega)
  rw [hb,show q=1 by omega,show chooseTwo (2*2+1+2)=21 by decide] at ht
  rw [show chooseTwo (2+1)=3 by decide] at hk
  refine ⟨?_,by omega,by omega,by omega⟩
  obtain ⟨E,O,hp,hee,hoo,-,ho,-⟩ := splitParity F
  have hh := fourBudget a₀.sizes
  have := a₀.budget
  have := a₀.odds
  have := a₀.mixed.sizes
  have := hp.length_eq;rw [List.length_append] at this
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show E.length=1 by omega)
  obtain ⟨o,rfl⟩ := List.length_eq_one_iff.mp (show O.length=1 by omega)
  have := perm_total hp
  simp at this
  have := hoo o (by simp)
  have := hee e (by simp)
  have := a₀.sizes o (hp.mem_iff.mpr (by simp))
  have := a₀.sizes e (hp.mem_iff.mpr (by simp))
  rw [show o=5 by omega,show e=4 by omega] at hp
  exact hp.trans (.swap ..)
end NoPairCase


theorem NoPairCase.corridor (a₀ : NoPairCase c F q b η)
    (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hc : longestCycle G (allV n) C) :
    2*b+2≤C.length ∧ C.length≤2*b+q+2 := by
  obtain ⟨hq,hb,he,hN,hn⟩ := a₀.params
  obtain ⟨h₁,h₂,-⟩ := a₀.palette
  have hs := noStringOf a₀.mixed a₀.avoids
  have hr := hs.room (by omega) hn hi hc.1
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_gt;intro hlow
  have hg := globalCycleBound hi hf hc
  by_cases hb' : b=2
  · obtain ⟨hp,hu,hη,hq'⟩ := a₀.twoBudgetForm hb'
    have hx := splitExact (n:=n) (b:=2) (by omega)
    rw [show chooseTwo (2+1)=3 by decide] at hx
    rw [hb',hq',show chooseTwo (2*2+1+2)=21 by decide] at h₁
    rw [hb'] at h₂
    exact fiveBlockTight hi hf hc (by omega) (by omega) hu (by omega) h₁
      (by rw [show 9=F.sum by omega];exact hs)
      (fun hh => a₀.avoids (rainbowContain (perm_contained hp) hh))
  have h₃ := paletteSlope (show 2≤b by omega) (by omega : 2*b+5≤n) (by omega :
    splitValue n b+2≤UsesColors c) hg
  obtain ⟨B,hB⟩ := cycleBlockExists hc
  let D := 2*b+q+2-C.length+2
  have hD : 4≤D ∧ D≤2*b ∧ F.sum≤C.length+D := by unfold D;omega
  have hh := globalBranchCost hi hf hB hs (by omega) (by omega : 2≤D) hD.2.2
  have hk := blockEndpoint hB hh hD.1 (by omega : b≤n) (by omega)
    (by omega) hD.2.1 (by omega)
  have hv := bottomStrict hq hb (by omega) (by omega : η=1 ∨ 2*q+2≤b)
    rfl (by omega) h₁ h₂ h₃ (by omega)
  exact Nat.not_lt_of_ge hk.1 hv

end
end MixedForest
