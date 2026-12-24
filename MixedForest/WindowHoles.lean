import MixedForest.TightPrice

/-! # Missing incidences on the two flanks of the maximum contact set -/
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


theorem innerHoles (G : Graph n) (ha : inside A S) :
    missing G S=missing G A + missing G (diffV S A) + holes G A (diffV S A) := by
  have h₀ := missingEq G S
  rw [splitRect G ha] at h₀
  have := missingEq G A
  have := missingEq G (diffV S A)
  have := holesTotal G (cutApart S A)
  have h₁ := twiceChoose (card S)
  have := twiceChoose (card A)
  have := twiceChoose (card (diffV S A))
  rw [←cardSubtract ha,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (card (diffV S A)) (card A)] at h₁
  rw [←cardSubtract ha] at h₀
  omega

theorem holesOut (G : Graph n) (ha : inside A S) :
    holes G A (outside A) = holes G A (diffV S A)+holes G (outside S) A := by
  have hi : inside (diffV S A) (outside A) := fun _ hh => hh.2
  rw [holesFlip, holesSplit G (show apart (outside A) A from fun _ hh => hh) hi,
    holesFlip G (diffV S A) A]
  congr 2
  funext i;apply propext
  unfold diffV outside
  have := ha i
  grind

theorem EndsCharge.shell (h : EndsCharge G S A I B p)
    (hw : card (diffV I B)=w) (hu : U=unionV I B) :
    inside U S ∧ apart A U ∧ card U=p+w ∧ countIn G U≤w*w := by
  subst U
  have hl := reverseGap (h.left.trans h.right.symm)
  have hi : inside I (unionV I B) := fun _ hh => .inl hh
  have he : diffV (unionV I B) I=diffV B I := by
    funext i;apply propext;unfold diffV unionV;grind
  have hp := cardSubtract hi
  rw [he,h.left,←hl,hw] at hp
  refine ⟨fun i hh => hh.elim (h.inI i) (h.inJ i),
    fun i hh hl => hl.elim (h.leftGap i hh) (h.rightGap i hh),hp.symm,?_⟩
  have h₁ : noCross G (diffV B I) (diffV B I) := fun _ _ hx hy => h.other _ _ hx.1 hy.1
  rw [splitRect G hi,he,h.clean.insideZero,h₁.insideZero,Nat.zero_add,
    contacts_comm,contacts_subset (show apart (diffV B I) I from fun _ hh => hh.2)
      (A:=diffV I B) (fun i j hh hj he => ⟨hj,fun hx => h.other _ _ hh.1 hx he⟩) (diff_in I B)]
  have ht := contactsBound G (show apart (diffV B I) (diffV I B) from fun _ hh h => hh.2 h.1)
  rw [←hl,hw] at ht
  exact ht

theorem EndsCharge.net (h : EndsCharge G S A I B p)
    (hw : card (diffV I B)=w) (ht : T=diffV S (unionV I B)) :
    inside A T ∧ inside T S ∧ card T+(p+w)=card S ∧
    missing G T+holes G T (diffV S T)+chooseTwo (p+w) ≤ missing G S+w*w := by
  obtain ⟨hi,ha,he,hc⟩ := h.shell hw rfl
  have hr : inside T S := ht ▸ diff_in _ _
  have hz : diffV S T=unionV I B := by
    rw [ht];funext i;apply propext
    unfold diffV;have := hi i;grind
  have hp := cardSubtract hr
  have hn := innerHoles G hr
  have hh := missingEq G (diffV S T)
  rw [hz,he] at hp hh
  rw [hz] at hn ⊢
  refine ⟨?_,hr,hp,by omega⟩
  rw [ht];exact fun i hh => ⟨h.inA i hh,ha i hh⟩


theorem ThirdCase.flanks (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
    (ha : A=into G (verts C) x) :
    ∃ P g, Orbit G (allV n) P g ∧ C.Perm P ∧
    (∀ i∈C, f (g i)=i) ∧ (∀ i∈C, g (f i)=i) ∧
    EndsCharge G (verts C) A (forward f A) (forward g A) p := by
  subst A
  obtain ⟨g',_,rfl,hfg',_,ha⟩ := h.charge
  obtain ⟨P,g,hg,hp,hgf,hfg⟩ := h.orbit.back
  refine ⟨P,g,hg,hp,hfg,hgf,?_⟩
  have he : forward g (into G (verts C) x) = forward g' (into G (verts C) x) := by
    have he (i) (hi : into G (verts C) x i) : g i=g' i :=
      h.orbit.inject (hp.mem_iff.mpr (hg.step (hp.mem_iff.mp hi.1))) (ha.inJ _ ⟨i,hi,rfl⟩)
        ((hfg _ hi.1).trans (hfg' _ hi.1).symm)
    funext i;apply propext;unfold forward
    exact ⟨fun ⟨i,hi,hh⟩ => ⟨i,hi,(he _ hi).symm.trans hh⟩,
      fun ⟨i,hi,hh⟩ => ⟨i,hi,(he _ hi).trans hh⟩⟩
  rwa [he]

theorem Orbit.avoidFlank (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : y∉C) (hl : 4≤C.length)
    (h₀ : C.length+1 < 2*card (into G (verts C) x)+card (into G (verts C) y)) :
    apart (into G (verts C) y) (forward f (into G (verts C) x)) := by
  rintro _ h' ⟨i,hi,rfl⟩
  exact Nat.not_le.mpr h₀ (h.touchCost trivial hx trivial hy hl hi h'.2)

namespace ThirdCase
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h


theorem offCount (hy : y∉C) :
    b+η≤card (into G (verts C) y)+countIn G (outside (verts C))+1 := by
  have hh := h.lostCross rfl
  have ho : apart (outside (verts C)) (verts C) := fun _ hh => hh
  have hi : outside (verts C) y := hy
  have he := removeOneCard hi
  rw [←h.width] at he
  rw [contacts_step _ ho hi,←he,Nat.mul_succ] at hh
  have := contactsMax (G:=G) (k:=b) (show apart (without (outside (verts C)) y)
    (verts C) from fun _ hh => hh.1) (fun _ hh => h.cap hh.1)
  omega

theorem twoShort (hg : Orbit G (allV n) P g) (hp : C.Perm P)
    (ha : A=into G (verts C) x)
    (h₁ : EndsCharge G (verts C) A I B b)
    (hi : I=forward f A) (hj : B=forward g A)
    (hd : card (diffV I B)=2) : False := by
  have hs := h.space
  have he := h.toNoPairCase.params
  have ht := h.tightLoss rfl
  have hc := h₁.orientedCost hd (κ:=2) (by omega)
  rw [←h.loss,show gapLoss 2 2=2 by decide] at hc
  have h₂ : η=0 := by omega
  obtain ⟨hin,hsub,hsize,hcut⟩ := h₁.net hd rfl
  have heq : diffV (verts C) (unionV I B)=A := by
    funext i;apply propext
    exact ⟨fun hh => by
      apply Classical.byContradiction;intro hy
      have := cardStrict hin hh hy;have := h₁.marks;omega,hin i⟩
  rw [heq,←h.loss] at hcut
  have hx := h.peak.2.1
  have hur (y) (hy : y∉C) : inside (into G (verts C) y) A := by
    have ho : apart (outside (verts C)) (verts C) := fun _ hh => hh
    have hi : outside (verts C) y := hy
    have hz₀ := removeOneCard hi
    rw [←h.width] at hz₀
    have hu := ht.2.2.1
    rw [contacts_step _ ho hi,←hz₀,Nat.mul_succ] at hu
    clear hi
    have := contactsMax (G:=G) (k:=b) (show apart (without (outside (verts C)) y)
      (verts C) from fun _ hh => hh.1) (fun _ hh => h.cap hh.1)
    have ha₁ : C.length+1<2*card (into G (verts C) x)+card (into G (verts C) y) :=
      by have := h.count;omega
    have hz := h.orbit.avoidFlank hx hy (by omega) ha₁
    have hz' := hg.avoidFlank (x:=x) (y:=y) (fun h => hx (hp.mem_iff.mpr h))
      (fun h => hy (hp.mem_iff.mpr h)) (by have := hp.length_eq;omega)
      (by rwa [←permSupport hp,←hp.length_eq])
    rw [←permSupport hp] at hz'
    intro i hh
    rw [←heq,hi,hj,ha]
    exact ⟨hh.1,fun ht => ht.elim (hz i hh) (hz' i hh)⟩
  have h₀ := contacts_subset (G:=G) (show apart (outside (verts C)) (verts C) from fun _ h => h)
    (fun y i hy hi hd => hur y hy i ⟨hi,hd⟩) h₁.inA
  have hd' := holesTotal G (show apart (outside (verts C)) A from fun _ hh ha => hh (h₁.inA _ ha))
  rw [←h₀,←h.width,h₁.marks,Nat.mul_comm w] at hd'
  apply h.toNoPairCase.thin h.repr.2.1 h₁.marks _ (by omega) (by omega)
  rw [holesOut G h₁.inA]
  have ht' : chooseTwo (b+2) = chooseTwo b+2*b+1 := by
    have := twiceChoose b;have := twiceChoose (b+2);grind
  omega

end ThirdCase

end
end MixedForest
