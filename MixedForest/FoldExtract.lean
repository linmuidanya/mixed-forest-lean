import MixedForest.FoldCritical

/-! # First-host and ordinary-host prices after a single fold -/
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

theorem longBudget (ha : ∀ i∈F,2≤i) (ht : 3∉F) :
    2*oddCount F + evenCount F ≤ matchingBudget F := by
  induction F with
  | nil => simp [oddCount,evenCount,matchingBudget]
  | cons i F ih =>
    have := ha i (by simp)
    simp at ht
    have := ih (fun i hi => ha _ (by simp [hi])) ht.2
    rw [oddCount,evenCount,matchingBudget]
    omega

theorem Critical.pairInitial (h : Critical F n) (h₂ : 2∈F) (ht : 3∉F) :
    3≤oddCount F ∧ 2*oddCount F+1≤matchingBudget F ∧ F.sum+2≤n := by
  have h₀ := (h.edgeAtLeastThree h₂).1
  have := longBudget h.mixed.1 ht
  have := count_even_pos.mpr h.mixed.2.2
  have := sum_eq_twice_budget_add_oddCount F
  have hh := h.space
  unfold initialPrice at hh
  split at hh <;> omega

theorem foldFirstCost (hn : n=2*b+q+3+w) (hb : 5≤b) (hw : w≤q+1)
    (hq : 3≤q) (hη : η≤1) :
    splitValue n b + (2*q-2+η) ≤ chooseTwo (2*b+q+1) := by
  have hs := splitExact (b:=b) (n:=n) (by omega)
  have hh := twiceChoose (b+1)
  have hc := twiceChoose (2*b+q+1)
  have ht := Nat.mul_le_mul_left b hw
  have := Nat.mul_le_mul_left b hb
  have := Nat.mul_le_mul_left q hq
  subst n
  grind

structure LongFold (c : Coloring n) (F : List Nat) (q b η w : Nat) (R : Graph n)
    (u v : Fin n) : Prop where
  critical : Critical F n
  hasPair : 2∈F
  noTriple : 3∉F
  count : oddCount F=q
  budget : matchingBudget F=b+2
  flag : soleExtra F=η
  width : n=2*b+q+3+w
  price : mixedValue n F<UsesColors c
  avoids : ¬HasRainbowCopy c F
  merged : Merged c R u v
  floor : splitValue (card (free u v)) b+(2*q-1+η) ≤ countIn R (free u v)
  second : chooseTwo (2*b+q+1)+1 ≤ countIn R (free u v)+2*b

theorem Critical.longFold (h : Critical F n) (h₂ : 2∈F) (ht : 3∉F) :
    ∃ c : Coloring n, ∃ q b η w R u v, LongFold c F q b η w R u v := by
  obtain ⟨c,hno,hc⟩ := h.exampleColor
  obtain ⟨hq,hb,hw⟩ := h.pairInitial h₂ ht
  obtain ⟨G,W,A,B,a,J,hf⟩ := h.fold h₂ (by omega) hc hno
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  let q := oddCount F
  let b := matchingBudget F-2
  let η := soleExtra F
  have hh : matchingBudget F=b+2 := by unfold b;omega
  have hs : F.sum=2*b+q+4 := by unfold q;have := sum_eq_twice_budget_add_oddCount F;omega
  have h₀ : n=2*b+q+3+card W := by have := hf.parameters.1;omega
  obtain ⟨hx,hl⟩ := hf.residualLoss (by omega) hr.toReserved
  have hi : η≤1 := by unfold η soleExtra;split <;> omega
  obtain ⟨ha,hd⟩ := edgePalette h₂ h.space.1 hh (show soleExtra F=η from rfl) hc
  rw [show F.sum-3=2*b+q+1 by omega] at ha
  refine ⟨c,q,b,η,card W,R,u,v,h,h₂,ht,rfl,hh,rfl,h₀,hc,hno,hr,?_,by omega⟩
  have hx' := free_card (adjNe hr.pair)
  rw [show card (free u v)=n-1-1 by omega]
  have hs₁ := splitStep (show b<n by omega)
  have hs₂ := splitStep (show b<n-1 by omega)
  by_cases h' : q+2≤card W
  · have := hl h';unfold q at *;omega
  have := foldFirstCost h₀ (by omega) (by omega) hq hi
  omega

theorem LongFold.residual (h : LongFold c F q b η w R u v) (hq : q≤4) :
    EdgeResidual c F q b η w R u v := by
  have := h.critical.pairInitial h.hasPair h.noTriple
  have := h.count
  have := h.budget
  have := sum_eq_twice_budget_add_oddCount F
  have := h.width
  have ht := h.critical.pairBand h.hasPair (.inl h.noTriple)
  refine ⟨h.critical.mixed,h.hasPair,h.count,h.budget,h.flag,by omega,h.width,by omega,by omega,
    by omega,by omega,by omega,h.avoids,ht,h.price,h.merged,?_,?_⟩
  · rw [reserveMargin,ite_eq_right (by omega : q≠2)]
    exact h.floor
  have := h.second;omega

end
end MixedForest
