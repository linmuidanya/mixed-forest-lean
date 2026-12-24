import MixedForest.RowMatching

/-! # Saturating a matching obstruction -/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {α : Type} {E H : α → α → Prop} {V U W D A B : List α} {a b c x y z : α}


def readyPair (E : α → α → Prop) (V : List α) (x y : α) : Prop :=
  ∃ A, V.Perm (x::y::A) ∧ Matched E A

theorem Matched.up (h : Matched E A) (hs : ∀ i j,E i j → H i j) : Matched H A := by
  obtain ⟨L,hL,hp⟩ := h
  exact ⟨_,hL,fun e he => hs _ _ (hp e he)⟩

def withPair (E : α → α → Prop) (x y i j : α) : Prop :=
  E i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x)

theorem matchAdd (hd : V.Nodup) (h : ¬Matched E V) (ha : Matched (withPair E x y) V) :
    readyPair E V x y := by
  obtain ⟨L,hL,hp⟩ := ha
  have hex : ∃ e∈L, ¬E e.1 e.2 := Classical.byContradiction fun he =>
    h ⟨_,hL,fun e he' => Classical.byContradiction (fun hn => he ⟨e,he',hn⟩)⟩
  obtain ⟨e,he,hn⟩ := hex
  have hl := hL.trans ((List.perm_cons_erase he).flatMap_right pairNodes)
  let T := (L.erase e).flatMap pairNodes
  change V.Perm (e.1::e.2::T) at hl
  have hi : V.Perm (x::y::T) := by
    rcases (hp _ he).resolve_left hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at hl
    · rw [h₁,h₂] at hl
      exact hl.trans (.swap _ _ _)
  have hs := List.nodup_cons.mp (hi.nodup_iff.mp hd)
  refine ⟨_,hi,_,.refl _,?_⟩
  intro g hg
  have h₁ : g.1∈T := List.mem_flatMap.mpr ⟨_,hg,by simp [pairNodes]⟩
  exact (hp g (List.mem_of_mem_erase hg)).resolve_right (by
    rintro (⟨h',_⟩|⟨h',_⟩)
    · exact hs.1 (List.mem_cons_of_mem _ (h' ▸ h₁))
    · exact (List.nodup_cons.mp hs.2).1 (h' ▸ h₁))

theorem matchSaturate (hd : V.Nodup) (h : ¬Matched E V) (hs : ∀ i j,E i j → E j i) :
    ∃ H : α → α → Prop, (∀ i j,E i j → H i j) ∧
      (∀ i j,H i j → H j i) ∧ ¬Matched H V ∧
      ∀ i∈V,∀ j∈V, ¬H i j → readyPair H V i j := by
  suffices ht : ∀ (L : List (α × α)) (R : α → α → Prop), ¬Matched R V → (∀ i j,R i j → R j i) →
      ∃ H : α → α → Prop, (∀ i j,R i j → H i j) ∧
       (∀ i j,H i j → H j i) ∧ ¬Matched H V ∧ ∀ e∈L, ¬H e.1 e.2 → readyPair H V e.1 e.2 by
    obtain ⟨H,h₀,h₁,h₂,h₃⟩ := ht (V.flatMap fun i => V.map (fun j => (i,j))) E h hs
    exact ⟨_,h₀,h₁,h₂,fun i hi j hj => h₃ (i,j)
      (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)⟩
  intro L
  induction L with
  | nil => exact fun R hR hr => ⟨R,fun _ _ h => h,hr,hR,by simp⟩
  | cons e L ih =>
    intro R hR hr
    by_cases ha : Matched (withPair R e.1 e.2) V
    · obtain ⟨A,hA,hp⟩ := matchAdd hd hR ha
      obtain ⟨H,h₀,h₁,h₂,h₃⟩ := ih R hR hr
      refine ⟨H,h₀,h₁,h₂,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hx
      · exact fun _ => ⟨_,hA,hp.up h₀⟩
      exact h₃ _ hx
    obtain ⟨H,h₀,h₁,h₂,h₃⟩ := ih _ ha (by unfold withPair;grind)
    refine ⟨H,fun i j h => h₀ i j (.inl h),h₁,h₂,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hx
    · exact fun hn => False.elim (hn (h₀ _ _ (.inr (.inl ⟨rfl,rfl⟩))))
    exact h₃ _ hx


def covers (E : α → α → Prop) (V : List α) (x : α) : Prop := ∀ y∈V,E x y

theorem saturatedMiddle (hd : V.Nodup) (hn : ¬Matched H V)
    (hs : ∀ i j,H i j → H j i)
    (hr : ∀ i∈V,∀ j∈V, ¬H i j → readyPair H V i j)
    (hx : x∈V) (hy : y∈V) (hz : z∈V)
    (hxy : H x y) (hyz : H y z) (hxz : ¬H x z) : covers H V y := by
  intro w hw
  apply Classical.byContradiction; intro hyw
  obtain ⟨L,hL,h₁⟩ := hr x hx z hz hxz
  obtain ⟨B,hB,h₂⟩ := hr y hy w hw hyw
  have hyL : y∈L := by
    have ha := hL.mem_iff.mp hy
    simp only [List.mem_cons] at ha;grind
  have hm := List.perm_cons_erase hyL
  have hv := hL.trans ((hm.cons z).cons x)
  have hT := List.nodup_cons.mp (hm.nodup_iff.mp ((List.nodup_cons.mp
    (List.nodup_cons.mp (hL.nodup_iff.mp hd)).2).2))
  have hU := List.nodup_cons.mp (hB.nodup_iff.mp hd)
  rcases matchExchange hs (h₁.perm hm) h₂ hT.1 hT.2 (List.nodup_cons.mp hU.2).2
    (fun h => hU.1 (List.mem_cons_of_mem _ h)) with ⟨i,hi,hni,ha⟩|⟨i,hi,hni,ha⟩
  · have hc := hv.mem_iff.mp (hB.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
    rcases List.mem_cons.mp hc with rfl|hh
    · exact hn ((ha.push hyz).perm
        (hv.trans ((List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons z).trans (.swap _ _ _)))).symm)
    rcases List.mem_cons.mp hh with rfl|hh
    · exact hn ((ha.push hxy).perm (hv.trans ((List.Perm.swap _ _ _).cons x)).symm)
    exact hni hh
  · have hl := (List.nodup_cons.mp ((hm.nodup_iff.mp ((List.nodup_cons.mp
      (List.nodup_cons.mp (hL.nodup_iff.mp hd)).2).2)))).1
    have hc := hB.mem_iff.mp (hL.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_erase hi))))
    have he : i=w := by
      rcases List.mem_cons.mp hc with rfl|hh
      · exact False.elim (hl hi)
      exact (List.mem_cons.mp hh).resolve_right hni
    subst i
    exact hn (ha.perm hB.symm)

end
end MixedForest
