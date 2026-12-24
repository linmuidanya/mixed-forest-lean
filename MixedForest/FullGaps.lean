import MixedForest.HoleSeed

/-! # Using the gap edges while retaining the chosen reserve color -/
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


namespace EdgeResidual
variable (h : EdgeResidual c F q b η w R u v)
include h


theorem multi (hh : η=0) :
    ∃ O k, (∀ i∈O, i%2=1) ∧ O.length=q ∧ matchingBudget O+k=b ∧
      contained F (2::(2*k+2)::O) := by
  obtain ⟨E,O,hp,_,ho,hes,hol,hmo⟩ := splitParity (F.erase 2)
  have hh' := List.perm_cons_erase h.pair
  have hF := hh'.trans (hp.cons 2)
  have hl := hF.length_eq
  rw [List.length_cons,List.length_append] at hl
  have hf := perm_parameters hh'
  have h₀ := hf.1; have h₁ := hf.2.1
  rw [matchingBudget] at h₀;rw [oddCount] at h₁
  have hη := h.flag
  have hc := count_components F
  have he := count_even_pos.mpr h.mixed.2.2
  have he' : 1≤E.length := by unfold soleExtra at hη;split at hη <;> omega
  have hE : ∀ i∈E, 2≤i := fun i hi => h.mixed.1 _ (hF.mem_iff.mpr (by simp [hi]))
  have hm := budget_length hE
  have := h.budget; have := h.odds
  refine ⟨O,matchingBudget E-1,ho,by omega,by omega,?_⟩
  let blocks := [2]::E::(O.map fun i => [i])
  have hb : blocks.flatten=2::(E++O) := by
    simp only [blocks,List.flatten_cons,(singleBlocks O).1];rfl
  have hk : blocks.map List.sum=2::(2*(matchingBudget E-1)+2)::O := by
    simp only [blocks,List.map_cons,(singleBlocks O).2]
    rw [show 2*(matchingBudget E-1)+2=E.sum by omega];simp
  rw [←hk];apply cutGroups;rwa [hb]

theorem sole (hh : η=1) :
    ∃ O k, (∀ i∈O, i%2=1) ∧ O.length+1=q ∧ matchingBudget O+k+1=b ∧
      F.Perm (2::(2*k+5)::O) := by
  obtain ⟨E,O,hp,_,ho,_,hol,_⟩ := splitParity (F.erase 2)
  have hh' := List.perm_cons_erase h.pair
  have hF := hh'.trans (hp.cons 2)
  have hl := hF.length_eq
  rw [List.length_cons,List.length_append] at hl
  have hf := (perm_parameters hh').2.1
  rw [oddCount] at hf
  have hη := h.flag
  have hc := count_components F
  have he' : E.length=0 := by unfold soleExtra at hη;split at hη <;> omega
  rw [List.length_eq_zero_iff.mp he',List.nil_append] at hF
  have := h.params;have := h.odds
  obtain ⟨i,hi,hv⟩ : ∃ i∈O, 5≤i := by
    apply Classical.byContradiction; intro hh
    have hs := sumAtMost (F:=O) (d:=3) (by
      intro i hi;have := ho i hi
      have h₁ : ¬5≤i := fun hm => hh ⟨i,hi,hm⟩
      omega)
    have ht := perm_total hF
    rw [List.sum_cons] at ht;omega
  have hk := ho i hi
  have hh := hF.trans ((List.perm_cons_erase hi).cons 2)
  have ht := (perm_parameters hh).1
  rw [matchingBudget,matchingBudget] at ht
  have hr := (List.perm_cons_erase hi).length_eq
  rw [List.length_cons] at hr
  have := h.budget
  refine ⟨O.erase i,i/2-2,fun j hj => ho j (List.mem_of_mem_erase hj),by omega,by omega,?_⟩
  rw [show 2*(i/2-2)+5=i by omega];exact hh

theorem closeGaps {s : Nat} (ha : inside A (free u v)) (hk : card A=b)
    (hs : 1≤s) (hu : s≤q) (hh : holes R A (diffV (free u v) A)+reserveMargin q η≤s*s)
    (hg : GapMatching R (diffV (free u v) A) s) (hb : 3≤b) : False := by
  have hl := h.params
  have ht := h.stronger
  have hf := cardSubtract ha
  have ho : holes R A (diffV (free u v) A)<2*card A ∧
      holes R A (diffV (free u v) A)+2+η*2≤card (diffV (free u v) A)-2 ∧
      (η=1 → 2≤s) := by
    have hy := Nat.mul_le_mul hu hu
    have hz : s=1 → s*s=1 := by intro h;rw [h]
    rcases (show q=2 ∨ q=3 ∨ q=4 by omega) with h'|h'|h' <;>
      rw [h'] at hy hh <;> simp [reserveMargin] at hh <;> omega
  apply h.avoid
  rcases hl.1 with hη|hη
  · obtain ⟨O,k,hO,hm,ho',hj⟩ := h.multi hη
    apply rainbowContain hj
    apply packWithReserve h.res.full h.res.pair (List.Perm.refl _)
    apply packGapEven hO ha (by omega) (by omega) hg hs ho.1
    intro j h₁ h₂
    exact rowSlotPrice (by omega : card A+O.length+1≤card (diffV (free u v) A)-2)
      (by omega) h₁ h₂
  obtain ⟨O,k,hO,hm,ho',hj⟩ := h.sole hη
  apply packWithReserve h.res.full h.res.pair hj
  apply packGapOdd hO ha (by omega) (by omega) hg (ho.2.2 hη) (by omega) ho.1
  intro j h₁ h₂
  exact rowSlotPrice (by omega : matchingBudget O+O.length+k+1≤card (diffV (free u v) A)-4)
    (by omega) h₁ h₂
end EdgeResidual

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem sparse (hb : 3≤b) : p≤1 := by
  apply Nat.le_of_not_gt;intro hp
  obtain ⟨A,ha,hk,hh,hg⟩ := h.twoGapCut hb hp
  apply h.toEdgeResidual.closeGaps ha hk h.rangeS.1 h.rangeS.2 _ hg hb
  simp [reserveMargin];omega
end EdgeCycle

end
end MixedForest
