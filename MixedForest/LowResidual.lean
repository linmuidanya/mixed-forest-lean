import MixedForest.LastJoin

/-! # The sparse residual cycle with one place missing -/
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


theorem shortExpense (hb : 3≤b) (hq : 2≤q) (hh : q≤4)
    (ht : 3≤q → 2*q≤b+1) (hc : 4*b+2*q≤3*w+10)
    (hs : b*(w+1)+2*b+2≤E+chooseTwo (b+q)+7)
    (he : 2*E≤3*w) : b=3 ∧ q=2 := by
  have := twiceChoose (b+q)
  have hm : 5*b*b≤(2*q+11)*b+3*q*(q+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
    have h' := Nat.mul_le_mul_left (2*a+3) hc
    grind
  by_cases hh' : q=2
  · subst q
    by_cases hl : b=3
    · omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤b by omega)
    grind
  specialize ht (by omega)
  rcases (show q=3 ∨ q=4 by omega) with h|h
  · subst q;obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤b by omega);grind
  subst q;obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤b by omega);grind

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem accounting :
    E+chooseTwo (2*b+s)=countIn R (free u v)+μ ∧
    countIn R (free u v)+μ+b*(w+d)+2*b+2+η≤
      UsesColors c+E+chooseTwo (b+s) := by
  have hs := h.dimensions
  have hx := h.toEdgeResidual.params
  have hd := h.exterior
  have hm := missingEq R (verts C)
  rw [←h.loss,hs.2.2.2.2.2.1] at hm
  have he := splitRect R h.insideC;rw [contacts_comm] at he
  have ht := h.toEdgeResidual.palette.2
  have hl := splitExact (show b≤n by omega)
  have h₀ : chooseTwo (2*b+s)+b*(w+d)+2*b=splitValue n b+chooseTwo (b+s) := by
    have := twiceChoose (b+1)
    have := twiceChoose (2*b+s)
    have := twiceChoose (b+s)
    rw [show n=2*b+s+(w+d)+2 by omega] at hl ⊢
    grind
  omega

theorem sparseOne (hb : 3≤b) (hp : p≤1) (hd : d=1) : False := by
  let X := diffV (free u v) (verts C)
  have hs := h.dimensions
  have hu := h.toEdgeResidual.params
  have hw := h.toEdgeResidual.boundedWidth hb
  have he := (h.sparsePrice (by omega) hp).1 hd
  have hc := h.toEdgeResidual.palette.1
  have hk := h.accounting
  rw [hd,show s=q by omega] at hk
  have hm : chooseTwo (2*b+q+1)=chooseTwo (2*b+q)+(2*b+q) := by
    have := twiceChoose (2*b+q+1);have := twiceChoose (2*b+q);grind
  have ht (i) (hi : X i) : 2≤degreeIn R (free u v) i := by
    have := h.res.price trivial hi.1
    have := h.stronger
    omega
  have hy : noCross R X (verts C) := by
    intro i j hi hj haj
    have h' := degreeDiff R h.insideC hi.1 hi.2
    have hs' : degreeIn R X i=0 := by
      rw [←intoEq R hi]
      apply Nat.eq_zero_of_not_pos
      intro h₀
      obtain ⟨z,hz,he'⟩ := cardPos h₀
      exact h.noTwo hd ⟨hi,j,hj,haj⟩ hz he'
    have := h.cap hi;have := ht i hi
    unfold X at hs';omega
  have hA : component R (free u v) (verts C) := by
    refine ⟨h.insideC,pathVertexConnected (openCycle (allCycle h.orbit.best.1)).1,?_⟩
    intro i j hi hj he
    exact Classical.byContradiction (fun hn => hy j i ⟨hj,hn⟩ hi (adjSym he))
  have hz : E=countIn R X := by
    have := h.exterior
    change E=countIn R X+contacts R X (verts C) at this
    rwa [hy.zero,Nat.add_zero] at this
  have hk' : card X=w+1 := by unfold X;omega
  have hy' := meanPrice h.res.toReserved (T:=X) (diff_in _ _) (diffClosed hA)
    (k:=3) (by omega) (by decide)
  obtain ⟨hb',hq⟩ := shortExpense hb (by omega) (by omega) h.stronger (by omega)
    (by omega) he
  have hh : hasCycle R X (card X) := by
    apply ore (by omega)
    intro i j hi hj _ _
    rw [←restrictDegree (diff_in _ _) (diffClosed hA) hi,
      ←restrictDegree (diff_in _ _) (diffClosed hA) hj]
    have := ht i hi;have := ht j hj;omega
  have hw' : w=2 := by
    obtain ⟨Q,hQ,hq'⟩ := hh
    have := sumCycles h.res h.avoid (by omega) h.orbit.best.1 (cycleWiden hQ (diff_in _ _))
      (compClosed hA) (fun _ h => h) (fun _ h => (hQ.2.2.1 _ h).2)
    omega
  exact h.avoid (reserveCliques h.res h.pair h.orbit.best.1 hA (by omega) (by omega) hh)
end EdgeCycle


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem sparseTwo (hb : 3≤b) (hp : p≤1) (hd : d=2) : False := by
  have he := (h.sparsePrice (by omega) hp).2 hd
  have hw := h.toEdgeResidual.boundedWidth hb
  have hg := h.prices.2
  rw [hd] at hg
  have := h.dimensions
  unfold firstTax at *
  split at hg <;> omega
end EdgeCycle

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h

theorem bottomTiny (hb : b=2) (hd : d=2) : False := by
  obtain ⟨hη,hp⟩ := h.special hb
  have hs := h.dimensions
  have ht := h.toEdgeResidual.params
  have hw := h.toEdgeResidual.ceiling
  rw [hb,hη] at hw
  have hl : s=1 := by omega
  have hi := h.spacing
  by_cases hm : p=2
  · have he := h.prices.1
    rw [hm] at hi
    have hu := (h.pay (by omega) (k:=4) (by omega) (by omega) (by omega)).1
    have h₀ := h.chord (k:=1) (by omega)
    rw [hm,show chooseTwo 2=1 by decide] at h₀
    rw [hb,hl,hη,show chooseTwo (2+1)=3 by decide] at he
    simp [reserveMargin] at he;omega
  have hx : p≤1 := by omega
  have hd' := (h.sparsePrice (by omega) hx).2 hd
  have hE := h.prices.2
  rw [hb,hl,hd] at hE
  let X := diffV (free u v) (verts C)
  have hno : ¬hasPath R X 3 := by
    apply h.toEdgeResidual.shortTriple (J:=[5]) _ h.orbit.best.1 (by simp;omega) (by decide)
    exact hp.trans ((List.Perm.swap _ _ []).cons 2)
  have hc := egAvoid (by decide) hno
  have hh := contactsMax (G:=R) (A:=X) (B:=verts C) (k:=1) (fun _ h => h.2)
    (fun _ hi => Nat.le_trans (h.cap hi) hx)
  have hl' : card X=w+2 := by unfold X;omega
  have he := h.exterior
  change E=countIn R X+contacts R X (verts C) at he
  unfold firstTax at hE
  split at hE <;> omega

theorem tiny : b=2 ∧ d=1 ∧ s=2 := by
  have ha := h.dimensions
  by_cases hb : 3≤b
  · have hp := h.sparse hb
    rcases (show d=1 ∨ d=2 by omega) with ha|ha
    · exact (h.sparseOne hb hp ha).elim
    exact (h.sparseTwo hb hp ha).elim
  have : d≠2 := h.bottomTiny (by omega)
  omega
end EdgeCycle

end
end MixedForest
