import MixedForest.MinorWindow

/-! # Promoting the unique deep position -/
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

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem endEdges : countIn G (unionV I B)≤w*w := by
  have h₁ : unionV I B=unionV (diffV B I) I := by
    funext i;apply propext;simp [unionV,diffV];grind
  have h₂ : apart (diffV B I) I := fun _ h => h.2
  have h₃ : noCross G (diffV B I) (diffV B I) :=
    fun _ _ hi hj => sp.cost.other _ _ hi.1 hj.1
  have h₄ : contacts G (diffV B I) I=contacts G (diffV B I) (diffV I B) :=
    contacts_subset h₂ (fun _ _ h hi he => ⟨hi,fun h' => sp.cost.other _ _ h.1 h' he⟩)
      (diff_in _ _)
  rw [h₁,countUnion G h₂,h₃.insideZero,sp.cost.clean.insideZero,Nat.zero_add,h₄]
  have h₅ := contactsBound G (show apart (diffV B I) (diffV I B) from
    fun _ h h' => h.2 h'.1)
  rwa [reverseGap (sp.cost.right.trans sp.cost.left.symm),sp.breaks] at h₅
end Spine

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem floorOne (hp : p=b) (hd : C.length=2*b+2) (hw : w=1) : False := by
  obtain ⟨hh,_,hv,_,_,_,_,hg,_⟩ := h.floorPrice hp hd
  obtain ⟨hc,ho,hr,hrow⟩ := h.sparseMain hp hd
  let U := unionV I B
  let T := diffV (verts C) U
  obtain ⟨P,g,hg'⟩ := h.trace.atFour (by omega) (by omega) hw
  obtain ⟨hu,ht,_,ha,_,hT,_⟩ := hg'.sizes
  have hb : card T=b+1 := hT.trans (by omega)
  have hn : noCross G W U := by
    intro y i hy hi he
    have h' := hrow y hy
    exact ha _ hi (hg'.allLabels (h.separation _ hy) rfl (by omega) i ⟨hu _ hi,he⟩)
  have hf : outside T=unionV W U := by
    rw [ho];funext i;apply propext;simp only [T,diffV,outside,unionV];grind
  have hs : countIn G (outside T)≤1 := by
    rw [hf,countUnion _ (show apart W U from fun _ hy hi => h.separation _ hy (hu _ hi)),
      ←hc,hn.zero,Nat.zero_add,Nat.add_zero]
    have ht := h.trace.endEdges;rw [hw] at ht;exact ht
  have h₁ : ∀i,T i → 3≤card (into G (outside T) i) := by
    intro i hi
    apply Nat.le_of_not_gt;intro h'
    exact h.toNoPairCase.smallOutside h.multiple h.evens hr hb hg hs hi (by omega)
  have h₂ : inside (regularPool C I B) (outside T) := by
    rintro i (hi|hi) hj
    · exact hi hj.1
    exact hj.2 (.inl hi.1)
  have h₃ : ∀i,regularPool C I B i → card (into G T i)<card T := by
    intro i hi
    have ht' := intoMono G i (A:=T) ht
    rcases hi with hi|hi
    · have := h.top (show W i by rwa [ho])
      rw [hT];omega
    have := h.trace.cost.regular i hi.1 hi.2
    rw [hT];omega
  have h₄ := h.higherCut hr hb
  have h₅ := h.trace.poolSize
  have h₆ := cardOutside T
  have h₇ := h.lengths
  have ht' : ThinBoard G T (regularPool C I B) q := by
    refine ⟨by omega,by omega,h₂,h₃,?_,by omega,h₁⟩
    rw [holesFlip];omega
  exact ht'.finish h.toNoPairCase h.multiple hr hb
end LastScene

end
end MixedForest
