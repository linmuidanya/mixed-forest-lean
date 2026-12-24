import MixedForest.TradeSpoke

/-! # The last six-cycle in the five, three, two case -/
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


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem finalThree (hb : b=2) (hd : d=1) :
    let X := diffV (free u v) (verts C)
    2*contacts R X (verts C)≤C.length ∧
    (2*contacts R X (verts C)=C.length → ∀ i, X i → card (into R (verts C) i)≠1) := by
  let X := diffV (free u v) (verts C)
  let A := fun z => verts C z ∧ ∃ i, X i ∧ adj R i z
  have ha : inside A (verts C) := fun _ hi => hi.1
  have hx : apart X (verts C) := fun _ hi => hi.2
  have hc : apart A X := fun i hi hv => hx i hv hi.1
  have hf : F.Perm (2::3::[5]) := (h.special hb).2.trans ((List.Perm.swap _ _ []).cons 2)
  have hh : 3∈F := hf.mem_iff.mpr (by simp)
  have hm := contactsMax (G:=R) hc (k:=1) (by
    rintro z ⟨hz,i,hi,he⟩
    have hi' : inside (into R X z) (verts [i]) := fun _ hv =>
      List.mem_singleton.mpr (h.common hd hh hv.1 hi ⟨hz,adjSym hv.2⟩ he)
    exact Nat.le_trans (cardMono hi') (by rw [cardList (by simp)];simp))
  have hs : ∀ z, A z → ¬A (f z) := by
    rintro z ⟨hz,i,hi,he⟩ ⟨_,j,hj,hf⟩
    exact h.banAdjacent hd hi hj ⟨hz,he⟩ hf
  have hp := h.orbit.separated ha hs
  change 2*contacts R X (verts C)≤C.length ∧ _
  have hq := contacts_subset (G:=R) hx (fun i j hi hj he => ⟨hj,i,hi,he⟩) ha
  rw [contacts_comm R X A] at hq
  refine ⟨by omega,?_⟩
  intro he i hi h₁
  change 2*contacts R X (verts C)=C.length at he
  obtain ⟨z,hz⟩ := cardPos (show 0<card (into R (verts C) i) by omega)
  obtain ⟨hu,j,hj,he'⟩ := h.orbit.opposite ha hs (by omega) z ⟨hz.1,i,hi,hz.2⟩
  have hn : i≠j := by
    intro hh;subst j
    have := h.dimensions
    exact h.orbit.noReturn hz.1 (k:=2) (by decide) (by omega)
      (unitSame (S:=into R (verts C) i) (by omega) ⟨hu,he'⟩ hz)
  exact h.separated hd (k:=2) hf (by decide) (by decide) hi hj hn hz he'
end EdgeCycle


theorem priceVertex (hh : ¬hasPath R S 3) (hx : S x) : degreeIn R S x≤1 := by
  rw [←intoEq R hx]
  apply Nat.le_of_not_gt;intro hv
  obtain ⟨i,j,hi,hj,hn⟩ := twoVerts hv
  exact hh ⟨_,path3 hi.1 hx hj.1 (adjSym hi.2) hj.2 hn,rfl⟩

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem finishTwo : False := by
  obtain ⟨hb,hd,hl⟩ := h.tiny
  obtain ⟨hη,hp⟩ := h.special hb
  have hw := h.toEdgeResidual.ceiling
  rw [hb,hη] at hw
  have hs := h.dimensions
  have ht := h.toEdgeResidual.params
  let X := diffV (free u v) (verts C)
  have hv : card X=w+1 := by unfold X;omega
  have hh : ¬hasPath R X 3 := h.toEdgeResidual.shortTriple (J:=[5])
    (hp.trans ((List.Perm.swap _ _ []).cons 2)) h.orbit.best.1 (by simp;omega) (by simp)
  have hE := h.exterior
  change E=countIn R X+contacts R X (verts C) at hE
  obtain ⟨hf,h₁⟩ := h.finalThree hb hd
  change 2*contacts R X (verts C)≤_ at hf
  have he := h.accounting.1
  rw [hb,hl,show chooseTwo (2*2+2)=15 by decide] at he
  have hc := h.toEdgeResidual.palette
  rw [hb,hη,show chooseTwo (2*2+2+1)=21 by decide] at hc
  have hz := splitExact (show 2≤n by omega)
  rw [show chooseTwo 3=3 by decide] at hz
  by_cases h₀ : 0<countIn R X
  · obtain ⟨i,j,hi,hj,hij⟩ := someInside h₀
    have hm : ¬hasRoot R (verts C) i := fun h' => h.noTwo hd ⟨hi,h'⟩ hj hij
    have hn : ¬hasRoot R (verts C) j := fun h' => h.noTwo hd ⟨hj,h'⟩ hi (adjSym hij)
    have hs' : card (into R (verts C) i)=0 := by
      apply Nat.eq_zero_of_not_pos;intro hh
      obtain ⟨j,hj⟩ := cardPos hh
      exact hm ⟨j,hj⟩
    have hD := h.res.price trivial hi.1
    rw [degreeDiff R h.insideC hi.1 hi.2,hs'] at hD
    have := priceVertex hh hi
    have := egAvoid (by decide) hh
    change UsesColors c≤countIn R (free u v)+2*(degreeIn R X i+0)+3 at hD
    apply h.avoid
    exact rainbowContain (perm_contained hp) (tradeSpoke h.res.full h.res.pair h.insideC hi hj
      hij hm hn (by omega) (by rw [←h.loss];omega) (by change 2≤contacts R X _; omega))
  have h₀' : noCross R X X := fun _ _ hi hj => noEdges (by omega : countIn R X=0) hi hj
  have hk : ∃ i, X i ∧ card (into R (verts C) i)≤1 := by
    apply Classical.byContradiction
    intro hn
    have := contactsMin (G:=R) (A:=X) (B:=verts C) (k:=2) (fun _ h => h.2) (by
      intro i hi;apply Nat.le_of_not_gt;intro h;exact hn ⟨i,hi,by omega⟩)
    omega
  obtain ⟨i,hi,hd'⟩ := hk
  have hD := h.res.price trivial hi.1
  rw [degreeDiff R h.insideC hi.1 hi.2,←intoEq R hi] at hD
  have h₃ : card (into R X i)=0 := by
    apply Nat.eq_zero_of_not_pos;intro hh
    obtain ⟨j,hj,hij⟩ := cardPos hh
    exact h₀' i j hi hj hij
  rw [h₃] at hD
  exact h₁ (by change 2*contacts R X _=_;omega) i hi (by omega)
end EdgeCycle


theorem twinReduced (h : IsMixed F) (h₂ : 2∈F) (hq : oddCount F=2)
    (he : evenCount F≤2) (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  induction n with
  | zero => have := h.sizes;have := sum_eq_twice_budget_add_oddCount F;omega
  | succ n ih =>
    by_cases ht : F.sum=n+1
    · rw [←ht];exact spanningClassification h
    apply Nat.le_antisymm _ (classification_lower _ _ h hn)
    apply arBound.mpr
    intro c hc
    apply Nat.le_of_not_gt; intro hu
    obtain ⟨b,η,w,R,u,v,hr⟩ := twinResidual h h₂ hq he (by omega)
      (by simp;exact ih (by omega)) hu hc
    obtain ⟨_,_,_,_,_,_,_,_,h'⟩ := hr.rim
    exact h'.finishTwo

/-- The two-odd-component branch with a real edge, with no restriction
on the even components, the occurrence of triples, or the host surplus. -/
theorem twoOddWithPair (h : IsMixed F) (h₂ : 2∈F) (hq : oddCount F=2)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases ht : F.sum=n
  · subst n;exact spanningClassification h
  by_cases hh : evenCount F≤2
  · exact twinReduced h h₂ hq hh hn
  obtain ⟨J,hj,_,he,hs,ho,h₂',hc⟩ := reduceEvens h (by omega)
  apply Nat.le_antisymm _ (classification_lower _ _ h hn)
  apply Nat.le_trans (monotoneAR hc (by omega))
  rw [twinReduced hj (h₂'.mpr h₂) (by omega) (by omega) (by omega),
    regroupValue (by omega) he hs ho h₂' (by omega)];omega

theorem Critical.edgeAtLeastThree (h : Critical F n) (h₂ : 2∈F) :
    3≤oddCount F ∧ ((3∉F ∧ edgeBand F n) ∨
      (3∈F ∧ oddCount F=3 ∧ 5≤matchingBudget F ∧ matchingBudget F≤6)) := by
  obtain ⟨ha,hb⟩ := h.withEdge h₂
  have hg : oddCount F≠2 := by
    intro ht
    obtain ⟨c,hc,he⟩ := h.exampleColor
    have := arBound.mp (Nat.le_of_eq (twoOddWithPair h.mixed h₂ ht h.fits)) c hc
    omega
  exact ⟨by omega,hb.imp_right (fun ⟨h₃,hh⟩ =>
    ⟨h₃,hh.resolve_left (fun h' => hg h'.1)⟩)⟩


theorem twoLongWithPair (h : IsMixed F) (h₂ : 2∈F) (hq : longer F=2)
    (hb : oddCount F+4≤matchingBudget F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply reduceWithEdge h h₂ (.inr (.inl ⟨hq.symm,hb⟩)) _ hn
  intro J hJ he _ ho _ u hu
  exact twoOddWithPair hJ he (by omega) hu

end
end MixedForest
