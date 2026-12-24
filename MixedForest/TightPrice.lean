import MixedForest.SixAttach

/-! # The exact excess allowance at the tight contact count -/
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


namespace ThirdCase
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h


theorem leastCost : chooseTwo b+2*b≤μ+2 := by
  obtain ⟨_,_,_,_,_,ha⟩ := h.charge
  have hc := ha.chord (κ:=2) (by have := h.space;omega)
  rw [←h.loss] at hc
  omega

theorem expense (he : X=active G (verts C)) :
    μ+b*w+η+card X≤chooseTwo b+2*b+contacts G X (verts C)+countIn G X+w-1 ∧
    μ+(2*b+2)+2+card X≤contacts G X (verts C)+countIn G X+w := by
  subst X
  have hs := h.toShortWindow.account h.length
  have hl := h.space
  rw [show C.length=2*b+2 by omega] at hs
  have hh := missingEq G (verts C)
  rw [←h.loss,show card (verts C)=2*b+2 by omega] at hh
  obtain ⟨h₃,h₄,_⟩ := h.toNoPairCase.palette
  have hs' := splitExact (show b≤n by omega)
  have hv := congrArg (b*·) hl.2.1
  have := twiceChoose b
  have := twiceChoose (b+1)
  have := twiceChoose (2*b+2)
  have := twiceChoose (2*b+1+2)
  grind

theorem fewestActive : 3≤card (active G (verts C)) := by
  let X := active G (verts C)
  have h₀ := h.expense (X:=X) rfl
  have h₁ := contactsMax (G:=G) (A:=X) (B:=verts C) (k:=b)
    (fun _ hx => hx.1) (fun _ hx => h.cap hx.1)
  have h₂ := partCliqueBound G X
  have h₃ := h.leastCost
  have hh := h.toNoPairCase.params
  have hw := h.space
  change 3≤card X
  apply Classical.byContradiction;intro ha
  have h₄ := chooseMonotone (show card X≤2 by omega)
  rw [show chooseTwo 2=1 by decide] at h₄
  have := Nat.mul_le_mul_left b (show card X≤2 by omega)
  have hw' : w≤4 := by
    by_cases he : 5≤w
    · have h₀' := Nat.mul_le_mul_left (b-1) (show card X≤2 by omega)
      have h₀'' := congrArg (·*card X) (Nat.sub_add_cancel (show 1≤b by omega))
      have := congrArg (b*·) (Nat.sub_add_cancel (show 2≤w by omega))
      have hw' := Nat.mul_le_mul_right (w-2) (show 2≤b by omega)
      grind
    omega
  omega

theorem pairedSum (hi : active G (verts C) i) (hj : active G (verts C) j)
    (he : adj G i j) : card (into G (verts C) i)+card (into G (verts C) j)+2≤2*b := by
  have hh := h.space
  have hg := h.toNoPairCase.params
  have hr (a b' : Fin n) (hu : active G (verts C) a) (hv : active G (verts C) b')
      (he : adj G a b') (he' : card (into G (verts C) a)=b) :
      2+card (into G (verts C) b')≤b := by
    obtain ⟨_,hf⟩ := h.orbit.pairedMaximum hu.1 hv.1 he rfl rfl (by omega) (by omega)
    by_cases hb : b=2
    · have h₁ := removeOneCard hu
      have h₂ := removeOneCard (show without (active G (verts C)) a b' from ⟨hv,(adjNe he).symm⟩)
      obtain ⟨z,⟨hz,hz₁⟩,hz₂⟩ := cardPos (show 0<card (without (without
        (active G (verts C)) a) b') by have := h.fewestActive;omega)
      have ht := h.orbit.attach54 hu.1 hv hz hz₁ hz₂ he (by omega) (by omega)
      obtain ⟨R,hR,hG⟩ := extendRainbow h.repr.2.1
      exact (h.avoids (((ht.perm (h.toNoPairCase.twoBudgetForm hb).1.symm).lift hG).rainbowCopy hR)).elim
    omega
  have := h.cap hi.1;have := h.cap hj.1
  have := hr i j hi hj he;have := hr j i hj hi (adjSym he)
  omega

theorem rootsMax (he : X=active G (verts C)) :
    contacts G X (verts C)+2*countIn G X≤b*card X := by
  subst X
  have hv := (h.toShortWindow.shallow h.length).matching
  suffices ∀ U, inside U (active G (verts C)) →
      contacts G U (verts C)+2*countIn G U≤b*card U from this _ (fun _ hh => hh)
  intro U
  generalize he : card U=l
  induction l using Nat.strongRecOn generalizing U with
  | ind l ih =>
    intro hi
    have ha : apart U (verts C) := fun i hu => (hi _ hu).1
    by_cases hu : noCross G U U
    · have ht := contactsMax (G:=G) (k:=b) ha (fun i hh => h.cap (hi _ hh).1)
      rw [hu.insideZero,←he];omega
    unfold noCross at hu
    simp only [Classical.not_forall,not_not] at hu
    obtain ⟨i,j,hi',hj',hij⟩ := hu
    have hv' : OneNeighbor G U := fun _ _ _ hx hy hz => hv _ _ _ (hi _ hx) (hi _ hy) (hi _ hz)
    have hj'' : without U i j := ⟨hj',(adjNe hij).symm⟩
    have h₁ := removeOneCard hi'
    have h₂ := removeOneCard hj''
    have hc := ih (card (without (without U i) j)) (by omega) _ rfl (fun _ hh => hi _ hh.1.1)
    have hh := h.pairedSum (hi _ hi') (hi _ hj') hij
    rw [contacts_step G ha hi',contacts_step G (show apart (without U i) (verts C)
      from fun _ h => ha _ h.1) hj'',matchedEdgeCount hv' hi' hj' hij,
      ←he,←h₁,←h₂,Nat.mul_succ b,Nat.mul_succ b]
    omega

end ThirdCase


namespace ThirdCase
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h


theorem allActive : active G (verts C)=outside (verts C) := by
  let X := active G (verts C)
  have h₀ := (h.expense (X:=X) rfl).1
  have h₁ := h.rootsMax (X:=X) rfl
  have h₂ := h.leastCost
  have hh := h.toNoPairCase.params
  funext i;apply propext
  have hi : inside X (outside (verts C)) := fun _ h => h.1
  refine ⟨hi i,fun hu => ?_⟩
  apply Classical.byContradiction;intro ha
  have hv := cardStrict hi hu ha
  rw [←h.width] at hv
  have := Nat.mul_le_mul_right (w-card X) (show 2≤b by omega)
  have := congrArg (b * ·) (Nat.sub_add_cancel (Nat.le_of_lt hv))
  have := Nat.mul_le_mul_left b (show 1≤w-card X by omega)
  grind

theorem tightLoss (he : X=outside (verts C)) :
    6≤w ∧ contacts G X (verts C)+2*countIn G X≤b*w ∧
    μ+b*w+η+1≤chooseTwo b+2*b+contacts G X (verts C)+countIn G X ∧
    μ+countIn G X+η+1≤chooseTwo b+2*b := by
  have hh := h.toNoPairCase.params
  have h₀ := h.expense (X:=X) (he.trans h.allActive.symm)
  have h₁ := h.rootsMax (X:=X) (he.trans h.allActive.symm)
  rw [he,←h.width] at h₀ h₁
  rw [he]
  have h₂ := h.leastCost
  have h₃ : b≤chooseTwo b+1 := by
    have := twiceChoose b
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2≤b by omega)
    subst b;grind
  have hw : 6≤w := by
    apply Classical.byContradiction;intro ha
    have := Nat.mul_le_mul_left b (show w≤5 by omega)
    omega
  omega

theorem lostCross (he : X=outside (verts C)) :
    b*w+η≤contacts G X (verts C)+countIn G X+1 := by
  have := h.tightLoss he;have := h.leastCost;omega

end ThirdCase

end
end MixedForest
