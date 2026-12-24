import MixedForest.PinDelete

/-! # A matching obstruction with only single deletions touching terminals counted -/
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

namespace PinCut
variable (h : PinCut G f U T S A Dₛ R₀)
include h

theorem price :
    card U+2*card (sunk S Dₛ)+card (activeHalf G S (living U Dₛ) Dₛ)+2 ≤
      card (living U Dₛ)+card A+card (isolatedStub T (living U Dₛ) Dₛ R₀) := by
  let W := living U Dₛ
  let L := intact S Dₛ
  let C := activeHalf G S W Dₛ
  let J := diffV (halfRow S Dₛ) C
  let B := isolatedStub T W Dₛ R₀
  let labels := (roster A).map tip ++ (roster B).map arm ++ (roster J).map (spareHalf Dₛ)
  have hb := h.barrier
  have pre : ∀ i ∈ (roster L).map left ++ (roster L).map right,
      i∈board U T S S ∧ i∉Dₛ := by
    intro i hi
    simp only [List.mem_append,List.mem_map,inRoster] at hi
    rcases hi with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨inLeft.mpr hx.1,hx.2.1⟩
    exact ⟨inRight.mpr hx.1,hx.2.2⟩
  have cover : ∀ a∈board U T S S, a∉Dₛ →
      a∉(roster L).map left ++ (roster L).map right →
      ∃ i∈labels, i∈board U T S S ∧ i∉Dₛ ∧ R₀ a i := by
    intro a ha han hao
    have ht (j : Fin n) (hj : W j) (hi : R₀ a (tip j)) :
        ∃ i∈labels, i∈board U T S S ∧ i∉Dₛ ∧ R₀ a i := by
      obtain ⟨i,hi',he⟩ := h.represented _ hj
      have hm := h.repIn _ hi'
      have h₁ : tip i∈ board U T S S := inTip.mpr hm.1
      exact ⟨tip i,by simp [labels,hi'],h₁,hm.2,hb.step ha (inTip.mpr hj.1) h₁ hj.2 hi he⟩
    by_cases hh : ∃ j, W j ∧ R₀ a (tip j)
    · obtain ⟨j,hj,hi⟩ := hh;exact ht j hj hi
    refine ⟨a,?_,ha,han,hb.refl a ha⟩
    have hp (i : Fin n) (hi : halfRow S Dₛ i) (he : spareHalf Dₛ i=a) :
        a∈labels := by
      have hj : J i := by
        refine ⟨hi,?_⟩
        rintro ⟨_,x,hx,he'⟩
        apply hh
        refine ⟨x,hx,hb.extendsRel _ _ ?_⟩
        rw [←he]
        unfold spareHalf;split <;> exact he'
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i,inRoster.mpr hj,he⟩)
    cases a with
    | tip i => exact False.elim (hh ⟨i,⟨inTip.mp ha,han⟩,hb.refl _ ha⟩)
    | arm i =>
      have hi : B i := ⟨inArm.mp ha,han,fun x hx h' => hh ⟨x,hx,h'⟩⟩
      simp [labels,hi]
    | left i =>
      have hi := inLeft.mp ha
      have hx : right i∈Dₛ := Classical.byContradiction fun hn =>
        hao (List.mem_append_left _ (List.mem_map.mpr ⟨i,inRoster.mpr ⟨hi,han,hn⟩,rfl⟩))
      exact hp i ⟨hi,.inr ⟨han,hx⟩⟩ (by simp [spareHalf,han])
    | right i =>
      have hi := inRight.mp ha
      have hx : left i∈Dₛ := Classical.byContradiction fun hn =>
        hao (List.mem_append_right _ (List.mem_map.mpr ⟨i,inRoster.mpr ⟨hi,hn,han⟩,rfl⟩))
      exact hp i ⟨hi,.inl ⟨hx,han⟩⟩ (by simp [spareHalf,hx])
  have hp := hb.crowd _ labels (rowBoardNd L) pre (intactPairs G f _) cover
  simp only [labels,List.length_append,List.length_map,rosterLen] at hp
  have hv := cardSubtract (show inside C (halfRow S Dₛ) from fun _ h => h.1)
  have := boardPay U S Dₛ
  unfold B J C W at *
  omega


theorem linked (hi : living U Dₛ i) (hj : living U Dₛ j) (hx : diffV S (sunk S Dₛ) x)
    (ha : adj G i x) (hb : adj G j x) : R₀ (tip i) (tip j) := by
  have he := h.barrier
  by_cases hc : left x∈Dₛ
  · have hd : right x∉Dₛ := fun hz => hx.2 ⟨hx.1,hc,hz⟩
    exact he.step (inTip.mpr hi.1) (inRight.mpr hx.1) (inTip.mpr hj.1) hd
      (he.extendsRel _ _ ha) (he.extendsRel _ _ hb)
  exact he.step (inTip.mpr hi.1) (inLeft.mpr hx.1) (inTip.mpr hj.1) hc
    (he.extendsRel _ _ ha) (he.extendsRel _ _ hb)

theorem stubHalf (hi : living U Dₛ i) (hj : isolatedStub T (living U Dₛ) Dₛ R₀ j)
    (hx : diffV S (sunk S Dₛ) x) (ha : adj G i x) (hb : adj G (f j) x) :
    activeHalf G S (living U Dₛ) Dₛ x := by
  have he := h.barrier
  have hc : right x∈Dₛ := by
    apply Classical.byContradiction;intro hn
    exact hj.2.2 i hi (he.step (inArm.mpr hj.1) (inRight.mpr hx.1) (inTip.mpr hi.1) hn
      (he.extendsRel _ _ hb) (he.extendsRel _ _ ha))
  exact ⟨⟨hx.1,.inr ⟨fun hn => hx.2 ⟨hx.1,hn,hc⟩,hc⟩⟩,i,hi,ha⟩

theorem foreign (hi : living U Dₛ i) :
    ∃ j,A j ∧ ∀ x, into G (diffV S (sunk S Dₛ)) i x →
      ∀ y, A y → adj G y x → y=j := by
  obtain ⟨j,hj,hij⟩ := h.represented i hi
  have he := h.barrier
  refine ⟨j,hj,?_⟩
  intro x hx y hy ha
  exact h.distinct _ _ hy hj (he.step (inTip.mpr (h.repIn y hy).1)
    (inTip.mpr hi.1) (inTip.mpr (h.repIn j hj).1) hi.2
    (h.linked (h.repIn y hy) hi hx.1 ha hx.2) hij)

theorem sparse (hx : diffV S (sunk S Dₛ) x) : card (into G A x)≤1 := by
  have ht : ∀ i j, into G A x i → into G A x j → i=j := by
    intro i j hi hj
    exact h.distinct i j hi.1 hj.1 (h.linked (h.repIn _ hi.1) (h.repIn _ hj.1) hx
      (adjSym hi.2) (adjSym hj.2))
  by_cases hp : 2≤card (into G A x)
  · obtain ⟨i,j,hi,hj,hn⟩ := twoVerts hp
    exact False.elim (hn (ht i j hi hj))
  omega


end PinCut

end
end MixedForest
