import MixedForest.MarkPairs

/-! # Edges between rows reaching the ends of a single gap -/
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

theorem notAhead (hi : i∈C) (hn : ¬A i) : ¬I (f i) := by
  intro hh
  rw [sp.ahead] at hh
  obtain ⟨j,hj,he⟩ := hh
  exact hn (sp.turn.inject (sp.cost.inA _ hj) hi he ▸ hj)

theorem notNext (hi : i∈C) (hn : ¬B i) : ¬A (f i) := by
  intro hh
  rw [←sp.behind] at hh
  obtain ⟨j,hj,he⟩ := hh
  exact hn (sp.turn.inject (sp.cost.inJ _ hj) hi he ▸ hj)

theorem atFour (hp : 2≤p) (hl : C.length=2*p+2) (hw : w=1) :
    ∃ P g,FourGap G C P x f g A I B (diffV (verts C) (unionV I B)) (unionV I B) p := by
  obtain ⟨P,g,og,he,hgf,hfg⟩ := sp.turn.back
  have hb : B=forward g A := by
    rw [←sp.behind]
    funext i;apply propext
    constructor
    · intro h;exact ⟨_,⟨_,h,rfl⟩,hgf _ (sp.cost.inJ _ h)⟩
    rintro ⟨u,⟨j,hj,rfl⟩,rfl⟩
    rwa [hgf _ (sp.cost.inJ _ hj)]
  exact ⟨P,g,sp.turn,og,he,hfg,hgf,sp.out,hl,hp,sp.anchor,sp.ahead,hb,sp.cost,
    sp.breaks.trans hw,rfl,rfl⟩
end Spine

namespace FourGap
variable (h : FourGap G C P x f g A I B T U b)
include h

theorem fromBoth (hy : y∉C) (he : 2≤card (into G U y)) :
    inside (diffV I B) (into G U y) ∧ inside (diffV B I) (into G U y) := by
  have h₀ := h.sizes.1
  have hh : inside (into G U y) (verts C) := fun _ hv => h₀ _ hv.1
  have hx : 2≤card (into G (verts C) y) := Nat.le_trans he (intoMono G y h₀)
  have hr : inside (into G U y) (unionV (diffV I B) (diffV B I)) := by
    intro i hi
    have ht := h.noMiddle hy rfl hx ⟨hh _ hi,hi.2⟩
    have hu := hi.1;rw [h.rim] at hu
    exact hu.elim (fun hi => .inl ⟨hi,ht hi⟩) (fun hi => .inr ⟨hi,fun hj => ht hj hi⟩)
  have h₁ := h.gap
  have h₂ := reverseGap (h.charge.right.trans h.charge.left.symm)
  have hc := cardJoin (diffV I B) (diffV B I)
  rw [insideEq hr (by omega)]
  exact ⟨fun _ h => .inl h,fun _ h => .inr h⟩
end FourGap


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem rimLoss (hp : 2≤p) (hl : C.length=2*p+2) (hw : w=1)
    (hi : i∉C) (hj : j∉C) (he : adj G i j)
    (hy : 2≤card (into G (unionV I B) i)) (hz : 2≤card (into G (unionV I B) j)) :
    False := by
  obtain ⟨P,g,h⟩ := sp.atFour hp hl hw
  obtain ⟨a,ha⟩ := cardPos (show 0<card (diffV I B) by rw [sp.breaks];omega)
  have hc := sp.cost.inI _ ha.1
  have ht := h.toRim _ (h.toLabel _ (.inl ha.1))
  have hn := sp.notAhead (sp.turn.step hc) (sp.notNext hc ha.2)
  have hv := (h.fromBoth hj hz).2 _ ⟨ht.resolve_left hn,hn⟩
  exact (sp.turn.rootSpacing sp.wide hi hj he rfl rfl).2.1 _
    ⟨hc,((h.fromBoth hi hy).1 _ ha).2⟩ ⟨sp.turn.step (sp.turn.step hc),hv.2⟩

end Spine


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem twoRims (hp : 2≤p) (hl : C.length=2*p+2) (hw : w=1)
    (hd : d=1) :
    surcharge G R S W (unionV I B)+2≤2*(n-C.length) := by
  let U := unionV I B
  let T : VSet n := fun i => i=x
  let ω (i : Fin n) := card (into G U i)+2*(@ite Nat (T i) (propDecidable (T i)) 1 0)
  have hi : inside U (verts C) := onUnion h.trace.cost.inI h.trace.cost.inJ
  have ht : apart W U := fun i hi' hj => h.separation _ hi' (hi i hj)
  have hu : W x := h.chosen (by omega)
  have h₁ (i) (hv : W i) : card (into G U i)≤2 :=
    (h.trace.flagged h.peak (h.separation _ hv)).2.1
  have hx : card (into G U x)=0 := by
    apply Nat.eq_zero_of_not_pos;intro h'
    obtain ⟨i,hi',ha⟩ := cardPos h'
    have hv : A i := by rw [h.trace.anchor];exact ⟨hi _ hi',ha⟩
    exact hi'.elim (h.trace.cost.leftGap _ hv) (h.trace.cost.rightGap _ hv)
  have hs : Rates G (verts C) W ω d 2 1 0 := by
    refine ⟨.inl rfl,fun _ => h.toShortWindow.shallow (by have := h.height;omega),?_,?_,?_,?_⟩
    · intro i hv
      by_cases h' : i=x
      · subst i;simp [ω,T,hx]
      simpa [ω,T,h'] using h₁ i hv
    · intro _ i hv hn
      have h' : i≠x := by
        rintro rfl
        obtain ⟨j,hj⟩ := cardPos (show 0<card A by rw [h.trace.cost.marks];omega)
        rw [h.trace.anchor] at hj
        exact hn ⟨j,hj⟩
      have he : card (into G U i)=0 := by
        apply Nat.eq_zero_of_not_pos;intro hx
        obtain ⟨j,hj,he⟩ := cardPos hx
        exact hn ⟨j,hi _ hj,he⟩
      simp [ω,T,h',he]
    · omega
    intro i j hv hz he _ _
    have hn := adjNe he
    by_cases he' : i=x
    · subst i
      have hh := h.trace.banRim h.trace.out (h.separation _ hz) he
        (by rw [h.trace.anchor];exact fun _ h => h)
      simp [ω,T,hx,show card (into G U j)=0 from hh,Ne.symm hn]
    by_cases he'' : j=x
    · subst j
      have hh := h.trace.banRim h.trace.out (h.separation _ hv) (adjSym he)
        (by rw [h.trace.anchor];exact fun _ h => h)
      simp [ω,T,hx,show card (into G U i)=0 from hh,hn]
    have := h₁ i hv
    have := h₁ j hz
    have : ¬ (2≤card (into G U i) ∧ 2≤card (into G U j)) :=
      fun h' => h.trace.rimLoss hp hl hw (h.separation _ hv) (h.separation _ hz) he h'.1 h'.2
    simp only [ω,T,he',he'',ite_false];omega
  have hz := hs.sum h.band h.lengths.1
    ((contactTally G ht).add ((within_tally W T).mul 2))
  have := hallCardPos (show within T W x from ⟨rfl,hu⟩)
  have hh := h.lift.external
  rw [hd] at hh
  have := h.lengths
  change partCost R S + countIn G W + contacts G W U + 2 ≤ _
  omega
end Scene


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem closeFour (hp : 2≤p) (hl : C.length=2*p+2) (hw : w=1)
    (hq : 3≤q) (hd : d=1) (hn : 4≤n-C.length)
    (hs : 3*(circleAllowance n q b η C.length p w+(n-C.length)+2*(n-C.length-1)) <
      C.length*(n-C.length-1)) : Confined G C A I B W := by
  intro i hi j hj
  by_cases hh : unionV A (unionV I B) j
  · exact hh
  obtain ⟨P,g,hh'⟩ := h.trace.atFour hp hl hw
  let U := diffV (verts C) (unionV I B)
  obtain ⟨_,ht,ha,hr,_,ht',he⟩ := hh'.sizes
  have hs' : inside (diffV (verts C) U) (unionV I B) := by
    intro z hv;exact Classical.byContradiction (fun h => hv.2 ⟨hv.1,h⟩)
  have hu := h.outsideLoss ht hs'
  have hR := h.rotateFails hq hd ht (fun z h' => hr _ (hh'.toRim _ h'))
    (by omega) hn (by
      intro z hz
      by_cases h' : A z
      · rw [h.trace.anchor] at h'
        exact ⟨x,h.trace.out,h'.2⟩
      have hb : z=j := unitSame (S:=diffV U A) (Nat.le_of_eq he) ⟨hz,h'⟩
        ⟨⟨hj.1,fun h => hh (.inr h)⟩,fun h => hh (.inl h)⟩
      exact ⟨i,h.separation _ hi,hb.symm ▸ hj.2⟩)
  have hx := h.twoRims hp hl hw hd
  have hv := h.reservePrice (by omega)
  rw [show 2*card U=C.length by change card U=p+1 at ht';omega] at hR
  rw [ht',Nat.add_mul,Nat.one_mul] at hu
  unfold circleAllowance comparisonRoom at hs
  omega

theorem confinedAtZero (hh : C.length=2*p+w) : Confined G C A I B W := by
  have hi := h.trace.cost
  have hu := peakEquality hi.inA (onUnion hi.inI hi.inJ)
    (show apart A (unionV I B) from fun _ h hv => hv.elim (hi.leftGap _ h) (hi.rightGap _ h))
    (by rw [h.trace.counts.1,hi.marks,h.lengths.2.2.1];omega)
  exact fun _ _ _ h => hu _ h.1
end Scene

end
end MixedForest
