import MixedForest.RoofColors

/-! # Host links between the interiors of two gaps -/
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

structure RimLeg (G : Graph n) (A K : VSet n) (i j : Fin n) : Prop where
  first : K i
  second : K j
  edge : adj G i j
  attach : Hook G A i

theorem RimLeg.other (hl : RimLeg G A K i j) (hh : Hook G A j) :
    RimLeg G A K j i := ⟨hl.second,hl.first,adjSym hl.edge,hh⟩

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem frontLeg (hi : diffV I B i) : RimLeg G A (gapRows C A I B) i (f i) := by
  obtain ⟨h₁,h₂,_,a,ha,_,he⟩ := sp.gapStart hi
  exact ⟨h₁,h₂,sp.turn.beside h₁.1,_,ha,adjSym he⟩

theorem rearHook (hi : B i) : Hook G A i :=
  ⟨_,sp.nextAnchor hi,adjSym (sp.turn.beside (sp.cost.inJ _ hi))⟩

theorem rearLeg (hi : depths C A I B i) (hs : spaced f (depths C A I B)) :
    RimLeg G A (gapRows C A I B) (f i) i :=
  ⟨(sp.nextDeep hi).1,gapDeep _ hi,adjSym (sp.turn.beside hi.1),
    sp.rearHook (sp.tailDeep hi hs).1⟩
end Spine

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem acrossLegs (h₁ : RimLeg G A (gapRows C A I B) u v)
    (h₂ : RimLeg G A (gapRows C A I B) i j)
    (hd : [u,v,i,j].Nodup) :
    col c v j=col c u v ∨ col c v j=col c i j := by
  have := h.blockedLink h₁.first h₁.second h₂.second h₂.first
    (by simp at hd;simp;grind) h₁.edge (adjSym h₂.edge) h₁.attach h₂.attach
  rwa [colSym c j i] at this

theorem pinCross (h₁ : RimLeg G A (gapRows C A I B) u z)
    (h₂ : RimLeg G A (gapRows C A I B) v z)
    (h₃ : RimLeg G A (gapRows C A I B) i j)
    (hd : [u,z,v,i,j].Nodup) :
    col c z j=col c i j := by
  have ha := h.acrossLegs h₁ h₃ (by simp at hd;simp;grind)
  have hb := h.acrossLegs h₂ h₃ (by simp at hd;simp;grind)
  have he := apartShade h.vivid h₁.edge h₂.edge (by simp at hd;grind) (adjNe h₁.edge)
  grind

theorem fourAndThree (h₁ : RimLeg G A (gapRows C A I B) u z)
    (h₂ : RimLeg G A (gapRows C A I B) v z)
    (h₃ : RimLeg G A (gapRows C A I B) i j)
    (hd : [u,z,v,i,j].Nodup) (ha : Hook G A j) : False := by
  have hβ := h.pinCross h₁ h₂ (h₃.other ha) (by simp at hd;simp;grind)
  rw [colSym c j i] at hβ
  have hs : Shield c G A (col c u z) := h.shielded h₁.first h₁.second h₁.edge
  have ht : Shield c G A (col c v z) := h.shielded h₂.first h₂.second h₂.edge
  have hw : Shield c G A (col c i j) := h.shielded h₃.first h₃.second h₃.edge
  have h₀ := apartShade h.vivid h₁.edge h₂.edge (by simp at hd;grind) (adjNe h₁.edge)
  have h₄ := apartShade h.vivid h₁.edge h₃.edge (by simp at hd;grind) (by simp at hd;grind)
  have h₅ := apartShade h.vivid h₂.edge h₃.edge (by simp at hd;grind) (by simp at hd;grind)
  by_cases hh : col c u i=col c u z
  · refine h.protectedFour h₁.first h₃.first h₁.second h₂.first
      (by simp at hd;simp;grind) ?_ (by rwa [hh]) ?_ ?_ h₂.attach
    · rw [colSym c i z,colSym c z v,hh,hβ];simp;grind
    · rwa [colSym c i z,hβ]
    · rwa [colSym c z v]
  by_cases he : col c u i=col c v z
  · refine h.protectedFour h₁.second h₁.first h₃.first h₃.second
      (by simp at hd;simp;grind) ?_ ?_ (by rwa [he]) hw ha
    · rw [colSym c z u,he];simp;grind
    · rwa [colSym c z u]
  refine h.paidFour (a:=col c u i) h₂.first h₁.second h₁.first h₃.first
    (by simp at hd;simp;grind) ?_ (.inr ht) ?_ (.inl rfl) h₂.attach h₃.attach
  · rw [colSym c z u];simp;grind
  · rw [colSym c z u];exact .inr hs

theorem noDepth (hz : depths C A I B z) : False := by
  obtain ⟨u,hu,hu'⟩ := h.trace.priorDeep hz h.isolated
  have hl := h.trace.frontLeg hu
  rw [hu'] at hl
  have hr := h.trace.rearLeg hz h.isolated
  obtain ⟨i,hi,hne⟩ := cardPos (show 0<card (without (diffV I B) u) by
    have := cardMinAfter (diffV I B) u;have := h.trace.breaks;have := h.twice;omega)
  have he := h.trace.frontLeg hi
  have hd := h.trace.tailDeep hz h.isolated
  have h₁ : u≠z := adjNe hl.edge
  have h₂ : u≠f z := fun e => hd.2 (e ▸ hu.1)
  have h₃ : u≠f i := fun e => (h.trace.gapStart hi).2.2.1 (e ▸ hu.1)
  have h₄ : z≠f z := (adjNe hr.edge).symm
  have h₅ : z≠i := fun e => hz.2 (.inr (.inl (e.symm ▸ hi.1)))
  have h₆ : z≠f i := fun e => hne (h.orbit.inject he.first.1 hl.first.1 (e.symm.trans hu'.symm))
  have h₇ : f z≠i := fun e => hd.2 (e.symm ▸ hi.1)
  have h₈ : f z≠f i := fun e => h₅ (h.orbit.inject hz.1 he.first.1 e)
  have h₉ := adjNe he.edge
  have hnod : [u,z,f z,i,f i].Nodup := by simp;grind
  by_cases hv : B (f i)
  · exact h.fourAndThree hl hr he hnod (h.trace.rearHook hv)
  have hx : depths C A I B (f i) := by
    refine ⟨he.second.1,?_⟩
    rintro (ha|hI|hB)
    · exact gapOff _ he.second ha
    · exact (h.trace.gapStart hi).2.2.1 hI
    exact hv hB
  have hy := h.trace.rearLeg hx h.isolated
  have h₁₀ := h.trace.tailDeep hx h.isolated
  have ha : u≠f (f i) := fun e => h₁₀.2 (e ▸ hu.1)
  have hb : z≠f (f i) := fun e => hz.2 (.inr (.inr (e.symm ▸ h₁₀.1)))
  have hc : f z≠f (f i) := fun e => h₆ (h.orbit.inject hz.1 hx.1 e)
  have hd' := adjNe hy.edge
  have hα := h.pinCross hl hr he hnod
  have hβ := h.pinCross hl hr hy (by simp;grind)
  have h' : i≠f (f i) := fun e => h₁₀.2 (e ▸ hi.1)
  exact apartShade h.vivid he.edge hy.edge h' h₉ (hα.symm.trans hβ)

end ChoiceRoof

end
end MixedForest
