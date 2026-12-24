import MixedForest.OddRemainder

/-! # Crossing deficits and disjoint nonhub edges in saturated gaps -/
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


theorem holeCap (G : Graph n) (ha : inside A S) (hk : card A=b)
    (he : splitValue (card S) b+k≤countIn G S) :
    holes G A (diffV S A)+k≤countIn G (diffV S A) := by
  have hh := cardSubtract ha
  have hm := missingEq G A
  have hd := holesTotal G (cutApart S A)
  have ht := splitExact (n:=card S) (b:=b) (by omega)
  have h₀ : splitValue (card S) b=chooseTwo b + card A*card (diffV S A) := by
    have := twiceChoose b;have := twiceChoose (b+1)
    rw [←hh] at ht; rw [hk] at ht ⊢
    grind
  rw [hk] at hm
  rw [h₀,splitRect G ha] at he
  omega

/-- The consecutive pairs are genuine disjoint edges of the representative. -/
structure GapMatching (G : Graph n) (Y : VSet n) (k : Nat) : Prop where
  pairs : ∃ (D : VSet n) (f : Fin n → Fin n), card D=k ∧ inside D Y ∧
    (∀ i, D i → Y (f i) ∧ ¬D (f i) ∧ adj G i (f i)) ∧ distinctOn f D

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem gapCut (hp : p=b)
    (hc : EndsCharge R (verts C) (into R (verts C) x) I B p)
    (hb : B=forward g (into R (verts C) x)) (hg : ∀ i∈C, g (f i)=i)
    (hr : card (diffV I B)=s)
    (hn : noCross R (diffV (free u v) (verts C)) (diffV (free u v) (verts C)))
    (ho : ∀ i, diffV (free u v) (verts C) i →
      inside (into R (verts C) i) (diffV (verts C) (unionV I B))) :
    ∃ A, inside A (free u v) ∧ card A=b ∧
      holes R A (diffV (free u v) A)+reserveMargin q η≤s*s ∧
      GapMatching R (diffV (free u v) A) s := by
  let A := into R (verts C) x
  let Y := diffV (free u v) A
  let U := unionV I B
  let X := diffV (free u v) (verts C)
  have hs := h.dimensions
  have ha : inside A (free u v) := fun i hi => h.insideC _ hi.1
  have hm : card A=b := hc.marks.trans hp
  obtain ⟨hu,hap,ht,he⟩ := hc.shell hr (U:=U) rfl
  have hv := cardSubtract hu
  have hA : A=diffV (verts C) U :=
    equalSupport (fun i hi => ⟨hi.1,hap i hi⟩) (by omega)
  have hi : inside U Y := fun i hh => ⟨h.insideC i (hu i hh),fun a => hap i a hh⟩
  have hx : diffV Y U=X := by
    funext i;apply propext
    change ((free u v i ∧ ¬A i) ∧ ¬U i) ↔ free u v i ∧ ¬verts C i
    rw [hA];have := hu i;unfold diffV;grind
  have hy : noCross R X U := by
    intro i j hx hj ha;exact (ho _ hx _ ⟨hu _ hj,ha⟩).2 hj
  have hh := holeCap R ha hm h.floor
  change holes R A Y+reserveMargin q η≤countIn R Y at hh
  rw [splitRect R hi,hx,contacts_comm,hy.zero,hn.insideZero] at hh
  refine ⟨A,ha,hm,by change holes R A Y+_≤_;omega,⟨⟨diffV I B,f,hr,?_,?_,?_⟩⟩⟩
  · exact fun _ hv => hi _ (Or.inl hv.1)
  · intro i hv
    have hv' := hc.inI i hv.1
    have hz := h.orbit.beside hv'
    have hf : ¬A (f i) := by
      intro ht;apply hv.2;rw [hb]
      exact ⟨f i,ht,hg i hv'⟩
    exact ⟨⟨h.insideC _ (h.orbit.step hv'),hf⟩,fun h' => hc.clean i _ hv.1 h'.1 hz,hz⟩
  exact fun i j hi hj => h.orbit.inject (hc.inI i hi.1) (hc.inI j hj.1)
end EdgeCycle


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem twoGapCut (hb : 3≤b) (hp : 2≤p) :
    ∃ A, inside A (free u v) ∧ card A=b ∧
      holes R A (diffV (free u v) A)+1+η≤s*s ∧
      GapMatching R (diffV (free u v) A) s := by
  have hl := h.dimensions
  have hh := h.toEdgeResidual.params
  have he := h.atMostBudget hb
  have hs := h.atLeastBudget hp
  have ht := (h.pay (by omega) (k:=2*b) (by omega) (by omega) (by omega)).1
  rw [Nat.mul_assoc] at ht
  have hy := h.prices.1
  simp only [reserveMargin,ite_true] at hy
  have hu := h.chord (k:=s) (by omega)
  rw [show p=b by omega] at hu
  have hw := twiceChoose b
  have hq : b*(w+d)≤E+2 ∧ (d=2 → b*(w+d)≤E) := by
    rcases (show s=1 ∨ s=2 by omega) with h|h <;> subst s
    · have := twiceChoose (b+1);simp at hu;grind
    have := twiceChoose (b+2);simp at hu;grind
  obtain ⟨g,B,hB,hf,hg,hc⟩ := h.charge
  have hm := h.closeRows hf hB rfl (by omega) (by omega) (by omega) hb hq.1 hq.2
  have hn := hc.room (w:=card (diffV _ _)) rfl
  have ha := gapPresent h.orbit hc.inA (I:=forward f (into R (verts C) x)) rfl hB hf
    (by rw [hc.marks];omega) (by rw [hc.marks];omega)
  let I := forward f (into R (verts C) x)
  have hr : card (diffV I B)=s := by
    apply Classical.byContradiction
    intro hh'
    unfold I at hh'
    have hd : d=1 := by omega
    apply h.longerBreak hd (by omega) (by omega) hc hf (g:=g) rfl hB (by omega)
    rw [show p=b by omega,←hd]

    exact hq.1
  obtain ⟨A,hi,hk,h₁,h₂⟩ := h.gapCut (by omega) hc hB hg hr hm.1 hm.2
  simp only [reserveMargin,ite_true] at h₁
  exact ⟨A,hi,hk,by omega,h₂⟩
end EdgeCycle

end
end MixedForest
