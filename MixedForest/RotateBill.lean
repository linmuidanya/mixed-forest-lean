import MixedForest.WholeRows

/-! # The doubled price of an alternating enlargement -/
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

def doubleCount (G : Graph n) (C : WalkList n) (D : VSet n) (i : Fin n) :=
  card (into G (verts C) i)+card (into G D i)

namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem extraPosition (hl : C.length=2*b+4)
    (_ht : inside T (verts C)) (hi : inside (unionV I B) T) (hc : card T=b+2)
    (hy : W y) :
    card (into G T y) ≤ card (into G (unionV I B) y)+(2-w) ∧
    (0<card (into G (unionV I B) y) → doubleCount G C T y≤b) := by
  have hw : w≤2 := by have := cardMono hi;rw [h.trace.counts.1] at this;omega
  have hv := h.rotationBounds hl hw
  have hm := h.trace.counts
  have hu := cardSubtract hi
  have hs := intoSplit G y hi
  have hz := cardMono (show inside (into G (diffV T (unionV I B)) y)
    (diffV T (unionV I B)) from fun _ h => h.1)
  have hf := h.trace.flagged h.peak (h.separation _ hy)
  have := h.limits
  unfold doubleCount
  exact ⟨by omega,fun h => by have := hf.2.2 h;omega⟩

theorem doubleAtRoot (ht : inside T (verts C)) (hn : apart T A) :
    doubleCount G C T x=b := by
  have hh : card (into G T x)=0 := by
    apply Nat.eq_zero_of_not_pos;intro he
    obtain ⟨i,hi,hx⟩ := cardPos he
    exact hn _ hi (by rw [h.trace.anchor];exact ⟨ht _ hi,hx⟩)
  unfold doubleCount;rw [hh,←h.count,Nat.add_zero]

theorem doubleBase (hl : C.length=2*b+4)
    (ht : inside T (verts C)) (hi : inside (unionV I B) T) (hc : card T=b+2)
    (hy : W y) : doubleCount G C T y≤b+1 := by
  have hs := h.extraPosition hl ht hi hc hy
  have hv := h.top hy
  have := h.limits
  by_cases hh : 0<card (into G (unionV I B) y)
  · exact Nat.le_succ_of_le (hs.2 hh)
  unfold doubleCount;omega

theorem doubleEdge (hl : C.length=2*b+4)
    (ht : inside T (verts C)) (hi : inside (unionV I B) T) (hc : card T=b+2)
    (hy : W y) (hz : W z) (he : adj G y z) :
    doubleCount G C T y+doubleCount G C T z≤2*b+1 := by
  have hh := h.extraPosition hl ht hi hc hy
  have hh' := h.extraPosition hl ht hi hc hz
  by_cases ha : 0<card (into G (unionV I B) y)
  · have := hh.2 ha;have := h.doubleBase hl ht hi hc hz;omega
  by_cases hb : 0<card (into G (unionV I B) z)
  · have := hh'.2 hb;have := h.doubleBase hl ht hi hc hy;omega
  have := h.limits
  have := h.band.pair y z hy hz he;have := h.lengths
  have := h.rotationBounds hl (by have := cardMono hi;rw [h.trace.counts.1] at this;omega)
  unfold doubleCount;omega

theorem doubleNear (hl : C.length=2*b+4)
    (ht : inside T (verts C)) (hi : inside (unionV I B) T) (hc : card T=b+2)
    (hy : W y) (he : adj G x y) :
    doubleCount G C T y<b := by
  have hx := h.own;have := h.count
  have hh := h.extraPosition hl ht hi hc hy
  have hu := h.trace.banRim h.trace.out (h.separation _ hy) he
    (by rw [h.trace.anchor];exact fun _ h => h)
  have := h.limits
  have := h.band.pair x y hx.1 hy he
  have := h.lengths
  have := h.rotationBounds hl (by have := cardMono hi;rw [h.trace.counts.1] at this;omega)
  unfold doubleCount;omega
end Roof

namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem doubled (hl : C.length=2*b+4)
    (ht : inside T (verts C)) (hi : inside (unionV I B) T) (hc : card T=b+2)
    (ha : apart T A) :
    2*(surcharge G R S W T + away R C) ≤
      2*(b*(n-C.length))+3*(n-C.length-1) := by
  have hw : w≤2 := by have := cardMono hi;rw [h.trace.counts.1] at this;omega
  obtain ⟨_,hd,hb,_⟩ := h.rotationBounds hl hw
  have h₀ := h.doubleAtRoot ht ha
  let Z : VSet n := fun i => i=x
  let ω (i : Fin n) := 2*doubleCount G C T i+3*(@ite Nat (Z i) (propDecidable (Z i)) 1 0)
  have h₁ : Rates G (verts C) W ω d (2*b+3) 4 0 := by
    refine ⟨.inl rfl,fun _ => h.toShortWindow.shallow (by have := h.height;omega),?_,?_,?_,?_⟩
    · intro i hv
      by_cases h' : i=x
      · subst i;simp [ω,Z,h₀]
      have := h.doubleBase hl ht hi hc hv
      simp only [ω,Z,h',ite_false];omega
    · intro _ i hv hn
      have h' : i≠x := by
        rintro rfl
        obtain ⟨j,hj⟩ := cardPos (show 0<card A by rw [h.trace.cost.marks];omega)
        rw [h.trace.anchor] at hj;exact hn ⟨j,hj⟩
      have he : card (into G (verts C) i)=0 := by
        apply Nat.eq_zero_of_not_pos;intro hx
        obtain ⟨j,hj⟩ := cardPos hx;exact hn ⟨j,hj⟩
      have := intoMono G i ht
      simp only [ω,Z,h',ite_false,doubleCount];omega
    · omega
    intro i j hv hz he _ _
    have hn := adjNe he
    by_cases he' : i=x
    · subst i
      have := h.doubleNear hl ht hi hc hz he
      simp only [ω,Z,h₀,Ne.symm hn,ite_false,ite_true];omega
    by_cases he'' : j=x
    · subst j
      have := h.doubleNear hl ht hi hc hv (adjSym he)
      simp only [ω,Z,h₀,hn,ite_false,ite_true];omega
    have := h.doubleEdge hl ht hi hc hv hz he
    simp only [ω,Z,he',he'',ite_false];omega
  have h' : apart W T := fun _ hz hy => h.separation _ hz (ht _ hy)
  have hz := h₁.sum h.band h.lengths.1
    ((((contactTally G h.separation).add (contactTally G h')).mul 2).add ((within_tally W Z).mul 3))
  have := hallCardPos (show within Z W x from ⟨rfl,h.own.1⟩)
  have he := h.lift.external
  rw [hd] at he
  rw [Nat.add_mul (2*b),Nat.mul_assoc 2 b] at hz
  have hs := h.lengths
  have := Nat.mul_le_mul_right (card (outside S)) hb
  have hu : b*(n-C.length)=b*card W+b*card (outside S) := by
    rw [←Nat.mul_add,show n-C.length=card W+card (outside S) by omega]
  rw [h.price.2];unfold surcharge;omega
end Roof

namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem oneExtra (hZ : inside Z (depths C A I B))
    (hs : spaced f Z) (hn : ∀ i,Z i → ∃ y,y∉C ∧ adj G y i) : card Z≤1 := by
  apply Nat.le_of_not_gt;intro hp
  have h₁ : inside (depths C A I B) (verts C) := diff_in _ _
  have h₂ := h.orbit.sparseIn h₁ hZ hs
  have := h.trace.residual
  have := h.trace.counts
  have := h.limits
  have hz : card Z=2 := by omega
  have hl : C.length=2*b+4 := by omega
  have hw : w≤2 := by have := cardMono hZ;omega
  have hA := h.trace.cost
  have h₃ : apart A Z := fun _ h' hv => (hZ _ hv).2 (.inl h')
  let U := unionV A Z
  have hu : inside U (verts C) := onUnion hA.inA (fun _ hv => h₁ _ (hZ _ hv))
  have he : card U=b+2 := by unfold U;rw [sizeDisjoint h₃,hA.marks,hz]
  have h₄ : spaced f U := by
    rintro i (hi|hi) (hv|hv)
    · exact hA.leftGap _ hv (by rw [h.trace.ahead];exact ⟨_,hi,rfl⟩)
    · exact (hZ _ hv).2 (.inr (.inl (by rw [h.trace.ahead];exact ⟨_,hi,rfl⟩)))
    · exact h.trace.notNext (hZ _ hi).1 (fun hb => (hZ _ hi).2 (.inr (.inr hb))) hv
    exact hs _ hi hv
  let T := diffV (verts C) U
  have ht : inside T (verts C) := diff_in _ _
  have ha : apart T A := fun _ hi h' => hi.2 (.inl h')
  have hi : inside (unionV I B) T := by
    intro i hi
    exact ⟨hi.elim (hA.inI _) (hA.inJ _),fun he => he.elim
      (fun h' => hi.elim (hA.leftGap _ h') (hA.rightGap _ h'))
      (fun h' => (hZ _ h').2 (.inr hi))⟩
  have ht' : card T=b+2 := by
    have := cardSubtract hu;have := h.lengths;unfold T;omega
  have h₅ := h.doubled hl ht hi ht' ha
  have h₆ := h.outsideLoss hu (show inside (diffV (verts C) U) T from fun _ h => h)
  obtain ⟨hq,hd,hb,_,h₇⟩ := h.rotationBounds hl hw
  have hR := h.rotateFails hq hd hu h₄ (by omega) (by omega) (by
    rintro i (hi|hi)
    · exact ⟨x,h.trace.out,adjSym (h.trace.toWitness hi)⟩
    exact hn _ hi)
  rw [show 2*card U=C.length by omega] at hR
  rw [he,Nat.add_mul] at h₆
  rw [Nat.mul_assoc] at h₇
  have := h.reservePrice (by omega)
  unfold circleAllowance comparisonRoom at h₇
  omega

theorem oneOutside (hy : y∉C) :
    card (into G (depths C A I B) y)≤min 1 (deepMax b C.length w) := by
  have he := h.trace.spareLimit (Y:=depths C A I B) (fun _ h => h)
    h.trace.residual (i:=y) (.inl hy)
  have hv := h.trace.counts
  have ho := h.oneExtra (Z:=into G (depths C A I B) y) (fun _ h => h.1)
    (fun _ h' hn => h.orbit.banNext h.trace.wide trivial hy ⟨h'.1.1,h'.2⟩ hn.2)
    (fun _ hi => ⟨y,hy,hi.2⟩)
  unfold deepMax;omega
end Roof

end
end MixedForest
