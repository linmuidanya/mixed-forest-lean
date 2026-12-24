import MixedForest.RimLink

/-! # Three disjoint leg colors complete a genuine path -/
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
variable {h0 π g0 ν α β γ k₀ : Nat}

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem directedPair (hi : diffV I B i) (hj : diffV I B j) (he : i≠j) :
    col c (f i) (f j)=col c i (f i) ∨ col c (f j) (f i)=col c j (f j) := by
  have hl := h.trace.frontLeg hi
  have hr := h.trace.frontLeg hj
  have hu := (h.trace.gapStart hi).2.2.1
  have hv := (h.trace.gapStart hj).2.2.1
  have hn : f i≠f j := fun e => he (h.orbit.inject hl.first.1 hr.first.1 e)
  have h₀ := adjNe hl.edge;have h₁ := adjNe hr.edge
  have h₂ := hi.1;have h₃ := hj.1
  rw [colSym c (f j) (f i)]
  exact h.acrossLegs hl hr (by simp;grind)

theorem directedTriple (hi : diffV I B i) (hj : diffV I B j) (hz : diffV I B z)
    (h₁ : i≠j) (h₂ : i≠z) (h₃ : j≠z)
    (h₄ : col c (f i) (f j)=col c i (f i))
    (h₅ : col c (f j) (f z)=col c j (f j)) : False := by
  have il := h.trace.frontLeg hi
  have jl := h.trace.frontLeg hj
  have zl := h.trace.frontLeg hz
  have iu := (h.trace.gapStart hi).2.2.1
  have ju := (h.trace.gapStart hj).2.2.1
  have zu := (h.trace.gapStart hz).2.2.1
  have hi' := hi.1;have hj' := hj.1;have hz' := hz.1
  have hij : f i≠f j := fun e => h₁ (h.orbit.inject il.first.1 jl.first.1 e)
  have hiz : f i≠f z := fun e => h₂ (h.orbit.inject il.first.1 zl.first.1 e)
  have hjz : f j≠f z := fun e => h₃ (h.orbit.inject jl.first.1 zl.first.1 e)
  have c₁ := apartShade h.vivid il.edge jl.edge h₁ (by intro e;exact ju (e ▸ hi'))
  have c₂ := apartShade h.vivid il.edge zl.edge h₂ (by intro e;exact zu (e ▸ hi'))
  have c₃ := apartShade h.vivid jl.edge zl.edge h₃ (by intro e;exact zu (e ▸ hj'))
  refine h.protectedFour il.second jl.second zl.second zl.first (by simp;grind) ?_ ?_ ?_ ?_ zl.attach
  · rw [h₄,h₅,colSym c (f z) z];simp;grind
  · rw [h₄];exact h.shielded il.first il.second il.edge
  · rw [h₅];exact h.shielded jl.first jl.second jl.edge
  · exact h.shielded zl.second zl.first (adjSym zl.edge)

/-- Orient the three pairs by the color of the linking edge.
There is a directed path through three vertices in either orientation. -/
theorem thirdLegs (hi : diffV I B i) (hj : diffV I B j) (hz : diffV I B z)
    (h₁ : i≠j) (h₂ : i≠z) (h₃ : j≠z)
    (h₄ : col c (f i) (f j)=col c i (f i)) : False := by
  rcases h.directedPair hj hz h₃ with hjz|hzj
  · exact h.directedTriple hi hj hz h₁ h₂ h₃ h₄ hjz
  rcases h.directedPair hi hz h₂ with hiz|hzi
  · exact h.directedTriple hi hz hj h₂ h₁ h₃.symm hiz hzj
  exact h.directedTriple hz hi hj h₂.symm h₃.symm h₁ hzi h₄

theorem impossible : False := by
  have hn : card (depths C A I B)=0 := by
    apply Nat.eq_zero_of_not_pos;intro hh
    obtain ⟨z,hz⟩ := cardPos hh
    exact h.noDepth hz
  have hg : 3≤card (diffV I B) := by
    rw [h.trace.breaks];have := h.limits;have := h.trace.counts;omega
  obtain ⟨i,j,hi,hj,hij⟩ := twoVerts (show 2≤card (diffV I B) by omega)
  obtain ⟨z,hz,hzi,hzj⟩ := moreThanTwoRows hg i j
  rcases h.directedPair hi hj hij with he|he
  · exact h.thirdLegs hi hj hz hij hzi.symm hzj.symm he
  exact h.thirdLegs hj hi hz hij.symm hzj.symm hzi.symm he
end ChoiceRoof

theorem roofExclusion : RoofExclusion := by
  intro n F q b η c 𝒯 G C R S W x f d A I B w L r h
  obtain ⟨_,_,_,_,_,_,_,h',hw|h₀⟩ := h.pick h.moreGaps
  · have := h'.moreGaps;omega
  exact h₀.impossible

end
end MixedForest
