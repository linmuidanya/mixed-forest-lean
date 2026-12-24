import MixedForest.ThreeOutside

/-! # The exterior budget at circumference N−3 -/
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


structure ThirdCase (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (x : Fin n) (f : Fin n → Fin n)
    (p w μ : Nat) : Prop extends ShortWindow c F q b η 𝒯 G C where
  length : C.length+3=F.sum
  orbit : Orbit G (allV n) C f
  peak : Peak G (allV n) C x
  least : ∀ Q y, longestCycle G (allV n) Q → Peak G (allV n) Q y →
    countIn G (verts C)≤countIn G (verts Q)
  width : w=card (outside (verts C))
  loss : μ=missing G (verts C)
  count : p=card (into G (verts C) x)

theorem ShortWindow.getThird (h : ShortWindow c F q b η 𝒯 G C)
    (hl : C.length+3=F.sum) :
    ∃ P x f p w μ, ThirdCase c F q b η 𝒯 G P x f p w μ := by
  obtain ⟨_,_,_,_,_⟩ := h.toNoPairCase.params
  obtain ⟨P,x,hP,hx,hmin⟩ := getPeak h.best (by rw [cardAll];omega)
  have := h.best.2 _ hP.1
  have := hP.2 _ h.best.1
  obtain ⟨f,hf⟩ := oriented hP
  exact ⟨P,x,f,_,_,_,h.toNoPairCase.window h.repr h.tight hP,by omega,hf,hx,hmin,rfl,rfl,rfl⟩

namespace ThirdCase
variable (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
include h


theorem space : 3≤w ∧ n=2*b+q+1+w ∧ C.length=2*b+q+1 ∧
    card (verts C)=2*b+q+1 := by
  have := cardOutside (verts C)
  have := cardList h.best.1.2.1
  have := h.width
  have := h.length
  have := h.toNoPairCase.params
  omega

theorem cap (hy : y∉C) : card (into G (verts C) y)≤p :=
  h.count ▸ h.peak.2.2 C h.best y trivial hy

theorem charge :
    ∃ g J, J=forward g (into G (verts C) x) ∧
      (∀ i∈C, f (g i)=i) ∧ (∀ i∈C, g (f i)=i) ∧
      EndsCharge G (verts C) (into G (verts C) x) (forward f (into G (verts C) x)) J p := by
  rw [h.count]
  exact h.orbit.charge h.peak (by have := h.space;have := h.toNoPairCase.params;omega) rfl rfl

theorem limited : 2*p≤2*b+q+1 := by
  obtain ⟨_,_,_,_,_,hc⟩ := h.charge
  have := cardMono (show inside (unionV _ _) (verts C) from
    fun _ hu => Or.elim hu (hc.inA _) (hc.inI _))
  rw [sizeDisjoint hc.leftGap,hc.marks,hc.left,h.space.2.2.2] at this
  omega

theorem pair (hi : i∉C) (hj : j∉C) (he : adj G i j) :
    3*(card (into G (verts C) i)+card (into G (verts C) j))≤2*(2*b+q+1) := by
  have hl := h.space
  have hp := h.toNoPairCase.params
  have ht := (h.orbit.tailLengths (by omega)
    (path2 (S:=allV n) trivial trivial he)
    (by intro a ha;change a∈[i,j] at ha;simp at ha;rcases ha with rfl|rfl <;> assumption)
    rfl rfl (by simp)).1
  rwa [hl.2.2.1] at ht

theorem account (hk : 2≤k) (hp : 2*p≤k)
    (hp' : 2*p=k → 2*b+q+1<3*p) :
    2*(UsesColors c+μ)≤2*chooseTwo (2*b+q+1)+k*w := by
  have hd := matchPrice (k:=k) (h.toShortWindow.shallow h.length).matching
    (B:=verts C) (fun _ hv => hv.1)
    (by intro i hi;have := h.cap hi.1;omega) (by
      intro i j hi hj he
      have := h.cap hi.1
      have := h.cap hj.1
      have := h.pair hi.1 hj.1 he
      omega)
  have hu := h.toShortWindow.account h.length
  have hs := activeSpace G (verts C)
  have hl := h.space
  have he := missingEq G (verts C)
  rw [←h.loss,hl.2.2.2] at he
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show card (active G (verts C))≤w by omega)
  have : 2*t≤k*t := Nat.mul_le_mul_right t hk
  rw [ht,Nat.mul_add k]
  omega

end ThirdCase

end
end MixedForest
