import MixedForest.WindowHoles

/-! # Alternation after promoting the middle of a four-gap -/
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


theorem unitSame (hs : card S≤1) (hx : S x) (hy : S y) : x=y := by
  apply Classical.byContradiction;intro hn
  have := removeOneCard hx
  have := removeOneCard (show without S x y from ⟨hy,Ne.symm hn⟩)
  omega

theorem insideEq (hi : inside S T) (he : card T≤card S) : S=T := by
  funext x;apply propext
  exact ⟨hi _,fun hx => Classical.byContradiction fun hh =>
    (Nat.not_lt.mpr he) (cardStrict hi hx hh)⟩

structure FourGap (G : Graph n) (C P : WalkList n) (x : Fin n)
    (f g : Fin n → Fin n) (A I B T U : VSet n) (b : Nat) : Prop where
  main : Orbit G (allV n) C f
  back : Orbit G (allV n) P g
  same : C.Perm P
  fg : ∀ i∈C, f (g i)=i
  gf : ∀ i∈C, g (f i)=i
  off : x∉C
  order : C.length=2*b+2
  big : 2≤b
  marks : A=into G (verts C) x
  front : I=forward f A
  rear : B=forward g A
  charge : EndsCharge G (verts C) A I B b
  gap : card (diffV I B)=1
  rim : U=unionV I B
  labels : T=diffV (verts C) U

namespace FourGap
variable (h : FourGap G C P x f g A I B T U b)
include h

theorem sizes :
    inside U (verts C) ∧ inside T (verts C) ∧ inside A T ∧ apart U T ∧
    card U=b+1 ∧ card T=b+1 ∧ card (diffV T A)=1 := by
  obtain ⟨hi,ha,hc,_⟩ := h.charge.shell h.gap h.rim
  have hs := cardList h.main.best.1.2.1
  have ht : inside A T := by rw [h.labels];exact fun i hi => ⟨h.charge.inA i hi,ha i hi⟩
  have hs' : card T=b+1 := by
    rw [h.labels];have := cardSubtract hi;have := h.order;omega
  exact ⟨hi,by rw [h.labels];exact diff_in _ _,ht,by rw [h.labels];exact cutApart _ _,
    hc,hs',by have := h.charge.marks;have := cardSubtract ht;omega⟩

theorem rimOr {i} (hi : i∈C) : U i ∨ T i := by
  rw [h.labels];exact or_iff_not_imp_left.mpr fun hh => ⟨hi,hh⟩

theorem toLabel (i) (hi : U i) : T (f i) := by
  obtain ⟨hs,_,ha,hb,hc,ht,hu⟩ := h.sizes
  have hz : ∀ j, B j → A (f j) := by
    intro j hj;rw [h.rear] at hj
    obtain ⟨a,h',rfl⟩ := hj
    rwa [h.fg _ (h.charge.inA _ h')]
  by_cases hj : B i
  · exact ha _ (hz i hj)
  have hi' := hi
  rw [h.rim] at hi'
  have hl : I i := Or.resolve_right hi' hj
  apply (h.rimOr (h.main.step (hs _ hi))).resolve_left
  intro hy
  let V := unionV A U
  have hv : inside (verts C) V := by
    refine h.main.round (A:=V) (hs _ hi) (Or.inr hi) ?_
    intro j hj'
    rcases hj' with hj'|hj'
    · right;rw [h.rim,h.front];exact Or.inl ⟨j,hj',rfl⟩
    · rw [h.rim] at hj'
      by_cases h' : B j
      · exact Or.inl (hz j h')
      have he := unitSame (Nat.le_of_eq h.gap) (show diffV I B j from
          ⟨Or.resolve_right hj' h',h'⟩) (show diffV I B i from ⟨hl,hj⟩)
      exact Or.inr (he.symm ▸ hy : U (f j))
  obtain ⟨j,hj'⟩ := cardPos (show 0<card (diffV T A) by omega)
  exact (hv j (h.sizes.2.1 _ hj'.1)).elim hj'.2 (fun h => hb j h hj'.1)

theorem toRim (i) (hi : T i) : U (f i) := by
  obtain ⟨hs,ht,_,ha,hb,hc,_⟩ := h.sizes
  have he := insideEq (show inside (forward f U) T from by
    rintro _ ⟨j,hj,rfl⟩;exact h.toLabel j hj)
    (by rw [h.main.arcSize hs,hb,hc];omega)
  apply (h.rimOr (h.main.step (ht _ hi))).resolve_right
  intro hh
  rw [←he] at hh
  obtain ⟨j,hj,h'⟩ := hh
  exact ha i ((h.main.inject (hs j hj) (ht _ hi) h') ▸ hj) hi

theorem backLabel (i) (hi : U i) : T (g i) := by
  have hm := h.sizes.1 _ hi
  apply (h.rimOr (h.same.mem_iff.mpr (h.back.step (h.same.mem_iff.mp hm)))).resolve_left
  intro hu;have hv := h.toLabel _ hu
  rw [h.fg _ hm] at hv
  exact h.sizes.2.2.2.1 _ hi hv

theorem backRim (i) (hi : T i) : U (g i) := by
  have hm := h.sizes.2.1 _ hi
  apply (h.rimOr (h.same.mem_iff.mpr (h.back.step (h.same.mem_iff.mp hm)))).resolve_right
  intro hu;have hv := h.toRim _ hu
  rw [h.fg _ hm] at hv
  exact h.sizes.2.2.2.1 _ hv hi

theorem markSide (i) (hi : T i) : forward f I i ∨ forward g B i := by
  obtain ⟨hs,ht,_,_,_,_,hh⟩ := h.sizes
  have hm := ht _ hi
  have hg := h.backRim i hi
  have hf := h.toRim i hi
  by_cases h' : A (g (g i))
  · left;exact ⟨g i,by rw [h.front];exact ⟨_,h',h.fg _ (hs _ hg)⟩,h.fg _ hm⟩
  by_cases h'' : A (f (f i))
  · right;exact ⟨f i,by rw [h.rear];exact ⟨_,h'',h.gf _ (hs _ hf)⟩,h.gf _ hm⟩
  have he := unitSame (Nat.le_of_eq hh) (show diffV T A (f (f i)) from
    ⟨h.toLabel _ hf,h''⟩) (show diffV T A (g (g i)) from ⟨h.backLabel _ hg,h'⟩)
  apply False.elim
  apply h.main.noReturn hm (k:=4) (by decide) (by have := h.big;have := h.order;omega)
  change f (f (f (f i)))=i
  rw [he,h.fg _ (hs _ hg),h.fg _ hm]

end FourGap


theorem Orbit.flankHit (h : Orbit G (allV n) C f)
    (ha : A=into G (verts C) x) (hi : I=forward f A)
    (hx : x∉C) (hy : y∉C) (hl : 4≤C.length)
    (hu : Y=into G (verts C) y) (hy' : Y i) (hi' : I i) :
    (∀ j, Y j → I j → j=i) ∧ apart Y (forward f I) := by
  subst A I Y
  obtain ⟨a,hx',rfl⟩ := hi'
  have ha' : x≠y := by rintro rfl;exact h.banNext hl trivial hx hx' hy'.2
  have hr (j) (hj : into G (verts C) x j) (hh : a≠j) :=
    h.otherSuccessor trivial hx trivial hy ha' hx' hy'.2 hl hj hh
  constructor
  · rintro _ hh ⟨j,hj,rfl⟩
    by_cases he : a=j
    · rw [he]
    exact ((hr j hj he).1 hh.2).elim
  · rintro _ hh ⟨_,⟨j,hj,rfl⟩,rfl⟩
    by_cases he : a=j
    · subst j
      exact h.banNext hl trivial hy hy' hh.2
    exact (hr j hj he).2 hh.2

theorem twoZones (hi : inside Y (unionV A B))
    (ha : ∀ i j, Y i → Y j → A i → A j → i=j)
    (hb : ∀ i j, Y i → Y j → B i → B j → i=j) : card Y≤2 := by
  have hp := cardSubtract (show inside (fun i => Y i ∧ A i) Y from fun _ h => h.1)
  by_cases ia : 2≤card (fun i => Y i ∧ A i)
  · obtain ⟨i,j,ii,jj,h⟩ := twoVerts ia
    exact (h (ha i j ii.1 jj.1 ii.2 jj.2)).elim
  by_cases ib : 2≤card (diffV Y (fun i => Y i ∧ A i))
  · obtain ⟨i,j,ii,jj,h⟩ := twoVerts ib
    exact (h (hb i j ii.1 jj.1 ((hi _ ii.1).resolve_left fun hi => ii.2 ⟨ii.1,hi⟩)
      ((hi _ jj.1).resolve_left fun hj => jj.2 ⟨jj.1,hj⟩))).elim
  omega

namespace FourGap
variable (h : FourGap G C P x f g A I B T U b)
include h

theorem frontTest (hy : y∉C) (he : Y=into G (verts C) y)
    (hy' : Y i) (hi' : I i) : (∀ j, Y j → I j → j=i) ∧ apart Y (forward f I) :=
  h.main.flankHit h.marks h.front h.off hy (by have := h.big;have := h.order;omega) he hy' hi'

theorem rearTest (hy : y∉C) (he : Y=into G (verts C) y)
    (hy' : Y i) (hi' : B i) : (∀ j, Y j → B j → j=i) ∧ apart Y (forward g B) := by
  have hp := h.same
  exact h.back.flankHit (x:=x) (by rw [←permSupport hp,h.marks]) h.rear
    (fun hi => h.off (hp.mem_iff.mpr hi)) (fun hi => hy (hp.mem_iff.mpr hi))
    (by have := h.big;have := h.order;have := hp.length_eq;omega)
    (by rw [←permSupport hp,he]) hy' hi'

theorem noMiddle (hy : y∉C) (he : Y=into G (verts C) y) (hs : 2≤card Y)
    (hy' : Y i) (hi' : I i) (hb' : B i) : False := by
  have hf := h.frontTest hy he hy' hi'
  have hg := h.rearTest hy he hy' hb'
  have hr (j) (hj : Y j) : j=i := by
    have hj' : j∈C := ((he ▸ hj) : into G (verts C) y j).1
    rcases h.rimOr hj' with hu|ht
    · rw [h.rim] at hu
      exact hu.elim (hf.1 _ hj) (hg.1 _ hj)
    exact ((h.markSide _ ht).elim (hf.2 _ hj) (hg.2 _ hj)).elim
  obtain ⟨j,k,hj,hk,hne⟩ := twoVerts hs
  exact hne ((hr _ hj).trans (hr _ hk).symm)

theorem allLabels (hy : y∉C) (he : Y=into G (verts C) y) (hs : 3≤card Y) :
    inside Y T := by
  have hr : inside Y (unionV U T) := fun i hi =>
    h.rimOr (((he ▸ hi) : into G (verts C) y i).1)
  have hk (i) (hi : Y i) (hu : U i) :
      (∀ j, Y j → U j → j=i) ∨ apart Y T := by
    rw [h.rim] at hu
    rcases hu with hu|hu
    · have hf := h.frontTest hy he hi hu
      by_cases hh : apart Y B
      · left;intro j hj hj'
        rw [h.rim] at hj'
        exact hf.1 _ hj (hj'.resolve_right (hh _ hj))
      unfold apart at hh
      simp only [Classical.not_forall,not_not] at hh
      obtain ⟨j,hj,hj'⟩ := hh
      have hg := h.rearTest hy he hj hj'
      exact Or.inr fun k h₁ h₂ => (h.markSide k h₂).elim (hf.2 _ h₁) (hg.2 _ h₁)
    · have hg := h.rearTest hy he hi hu
      by_cases hh : apart Y I
      · left;intro j hj hj'
        rw [h.rim] at hj'
        exact hg.1 _ hj (hj'.resolve_left (hh _ hj))
      unfold apart at hh
      simp only [Classical.not_forall,not_not] at hh
      obtain ⟨j,hj,hj'⟩ := hh
      have hf := h.frontTest hy he hj hj'
      exact Or.inr fun k h₁ h₂ => (h.markSide k h₂).elim (hf.2 _ h₁) (hg.2 _ h₁)
  intro i hi
  apply (hr i hi).resolve_left
  intro hu
  suffices card Y≤2 by omega
  rcases hk i hi hu with hh|hh
  · apply twoZones hr (fun j k hj hk hu hv => (hh j hj hu).trans (hh k hk hv).symm)
    obtain ⟨_,_,_,_,_,ht,_⟩ := h.sizes
    rw [h.rim] at hu
    rcases hu with hu|hu
    · have hf := (h.frontTest hy he hi hu).2
      have h₁ := cardSubtract (show inside (forward f I) T from by
        rintro _ ⟨a,ha,rfl⟩;exact h.toLabel a (by rw [h.rim];exact Or.inl ha))
      rw [h.main.arcSize h.charge.inI,h.charge.left] at h₁
      exact fun j k hj hk h₀ h₂ => unitSame (S:=diffV T (forward f I)) (by omega)
        ⟨h₀,hf _ hj⟩ ⟨h₂,hf _ hk⟩
    · have hg := (h.rearTest hy he hi hu).2
      have h₁ := cardSubtract (show inside (forward g B) T from by
        rintro _ ⟨a,ha,rfl⟩;exact h.backLabel a (by rw [h.rim];exact Or.inr ha))
      rw [h.back.arcSize (by rw [←permSupport h.same];exact h.charge.inJ),h.charge.right] at h₁
      exact fun j k hj hk h₀ h₂ => unitSame (S:=diffV T (forward g B)) (by omega)
        ⟨h₀,hg _ hj⟩ ⟨h₂,hg _ hk⟩
  · apply twoZones (A:=I) (B:=B)
    · intro j hj;rw [←h.rim];exact (hr _ hj).resolve_right (hh j hj)
    · exact fun j k hj hk h₁ h₂ => ((h.frontTest hy he hj h₁).1 k hk h₂).symm
    · exact fun j k hj hk h₁ h₂ => ((h.rearTest hy he hj h₁).1 k hk h₂).symm
end FourGap

end
end MixedForest
