import MixedForest.TipContacts

/-! # Missing incidences paid by separated terminal classes -/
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


variable {V O D₀ J₀ : VSet n}
variable {R₀ : Pin n → Pin n → Prop} {Dₛ Zₛ : List (Pin n)}

open Pin

theorem cardUnionCap (A B : VSet n) : card (unionV A B)≤card A+card B := by
  have := cardSubtract (show inside A (unionV A B) from fun _ h => .inl h)
  have := cardMono (show inside (diffV (unionV A B) A) B from fun x h => h.1.resolve_left h.2)
  omega


namespace PinCut
variable (h : PinCut G f U T S A Dₛ R₀)
include h

theorem countPin (ht : TipRoom G U T S f q ℓ r) :
    0<card A ∧ card A≤card (living U Dₛ) ∧ card (living U Dₛ)≤2*q ∧
    card (sunk S Dₛ)≤card S := by
  have hh := h.price
  have hv := cardMono (show inside (living U Dₛ) U from fun _ h => h.1)
  have hi := cardMono h.repIn
  have h₁ := cardMono (show inside (isolatedStub T (living U Dₛ) Dₛ R₀) T from fun _ h => h.1)
  have h₂ := ht.terms
  have h₃ := ht.stub
  have h₄ := ht.hi
  refine ⟨?_,hi,by omega,cardMono (fun _ h => h.1)⟩
  by_cases he : 0<card (living U Dₛ)
  · obtain ⟨x,hx⟩ := cardPos he
    obtain ⟨j,hj,_⟩ := h.represented _ hx
    have := removeOneCard hj;omega
  omega

theorem priceTip (ht : TipRoom G U T S f q ℓ r) :
    (card A-1)*(card S-card (sunk S Dₛ))+
      (card (living U Dₛ)-card A)*((r-card (sunk S Dₛ))*(card A-1))≤holes G U S := by
  let W := living U Dₛ
  let P := diffV W A
  let N := diffV S (sunk S Dₛ)
  have hw : inside W U := fun _ h => h.1
  have hn : inside N S := fun _ h => h.1
  have hsep : apart W N := fun i hi hy => ht.sep _ (hw _ hi) (hn _ hy)
  have h₀ := h.countPin ht
  have ha := h.liveContacts ht (show inside A A from fun _ hi => hi)
    (show inside N N from fun _ hi => hi) (fun _ _ _ he => he.1)
  have hc := holesTotal G (show apart A N from fun i hx => hsep _ (h.repIn _ hx))
  have hp := holesFloor G (show apart P N from fun i hi => hsep _ hi.1)
    (show inside P P from fun _ hi => hi)
    (k:=(r-card (sunk S Dₛ))*(card A-1)) (fun _ hi => h.liveRemainder ht hi.1)
  have hm := holesMono G ht.sep hw hn
  rw [holesSplit G hsep h.repIn] at hm
  have hk := cardSubtract (show inside (sunk S Dₛ) S from fun _ hi => hi.1)
  have hg := cardSubtract h.repIn
  rw [show card S-card (sunk S Dₛ)=card N by unfold N;omega,
    show card (living U Dₛ)-card A=card P by unfold P W;omega,Nat.sub_mul,Nat.one_mul]
  rw [Nat.mul_comm _ (card P)] at hp
  unfold P W N at *
  omega

theorem priceStub (ht : TipRoom G U T S f q ℓ r)
    (hj : isolatedStub T (living U Dₛ) Dₛ R₀ j) :
    let v := card S-card (into G S (f j))
    let L := card (sunk S Dₛ)
    let u := card (living U Dₛ)
    let l := card (activeHalf G S (living U Dₛ) Dₛ)
    (r-L)*card A ≤ v+l ∧ u*(card S-L)+(2*q-u)*v≤
      holes G U S+(u-(card A-1))*(v+l) := by
  let W := living U Dₛ
  let N := diffV S (sunk S Dₛ)
  let C := activeHalf G S W Dₛ
  let P := unionV (diffV S (into G S (f j))) C
  let Y : VSet n := fun i => N i ∧ P i
  have hw : inside W U := fun _ h => h.1
  have hn : inside N S := fun _ h => h.1
  have hsep : apart W N := fun i hi hy => ht.sep _ (hw _ hi) (hn _ hy)
  have h₀ := h.countPin ht
  have hP : card Y≤card S-card (into G S (f j))+card C := by
    have := cardMono (show inside Y P from fun _ hi => hi.2)
    have := cardUnionCap (diffV S (into G S (f j))) C
    have := cardSubtract (show inside (into G S (f j)) S from fun _ h => h.1)
    unfold P at *;omega
  have hY : inside Y N := fun _ h => h.1
  have huse : ∀ x i, W x → N i → adj G x i → Y i := by
    intro x i hx hi he
    refine ⟨hi,?_⟩
    by_cases ha : adj G (f j) i
    · exact .inr (h.stubHalf hx hj hi he ha)
    exact .inl ⟨hi.1,fun h => ha h.2⟩
  have hy := h.liveContacts ht (show inside A A from fun _ hi => hi) hY
    (fun x i hx hi => huse x i (h.repIn x hx) hi.1 hi.2)
  dsimp only
  refine ⟨Nat.le_trans hy.1 (Nat.le_trans hy.2 hP),?_⟩
  have hc := contactsMax (G:=G) (show apart (diffV W A) Y from
    fun i hi hy => hsep _ hi.1 hy.1) (k:=card Y)
    (fun _ _ => cardMono (fun _ h => h.1))
  have hh := holesTotal G hsep
  rw [contacts_subset hsep huse hY,contacts_split G h.repIn
    (show apart W Y from fun i hi hy => hsep _ hi hy.1)] at hh
  have hf := holesFloor G (show apart (diffV U W) S from fun _ h => ht.sep _ h.1)
    (show inside (diffV U W) (diffV U W) from fun _ hi => hi)
    (k:=card S-card (into G S (f j))) (by
      intro i hi
      have := ht.prior _ hj.1 i hi.1
      have := cardMono (show inside (into G S (f j)) S from fun _ h => h.1)
      omega)
  have hm := holesMono G (show apart W S from fun _ h => ht.sep _ h.1) (fun _ h => h) hn
    (U:=W)
  have ht' := holesSplit G ht.sep hw
  have hk := cardSubtract (show inside (sunk S Dₛ) S from fun _ hi => hi.1)
  have hg := cardSubtract h.repIn
  have hr := cardSubtract hw
  have hu := ht.terms
  have hh' := Nat.mul_le_mul_right (card (diffV W A)+1) hP
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at hh'
  rw [show card S-card (sunk S Dₛ)=card N by unfold N;omega,
    show 2*q-card (living U Dₛ)=card (diffV U W) by unfold W at *;omega,
    show card (living U Dₛ)-(card A-1)=card (diffV W A)+1 by unfold W;omega]
  rw [Nat.mul_comm] at hf
  rw [Nat.mul_comm (card (diffV W A)+1),Nat.mul_add _ (card (diffV W A)) 1,Nat.mul_one]
  unfold C W N at *
  omega

end PinCut

end
end MixedForest
