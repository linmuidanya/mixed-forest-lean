import MixedForest.Intervals

/-! # Contact sets, their two flanks and strict interiors -/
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

structure Spine (G : Graph n) (C : WalkList n) (x : Fin n) (f : Fin n → Fin n)
    (A I B : VSet n) (p w : Nat) : Prop where
  turn : Orbit G (allV n) C f
  wide : 4≤C.length
  out : x∉C
  anchor : A=into G (verts C) x
  ahead : I=forward f A
  behind : forward f B=A
  cost : EndsCharge G (verts C) A I B p
  breaks : card (diffV I B)=w

theorem Contour.spine (a₀ : Contour c F q b η 𝒯 G C R S W x f p d) :
    ∃ A I B w,Spine G C x f A I B p w := by
  have ht := a₀.lengths
  let A := into G (verts C) x
  obtain ⟨g,B,hB,hf,_,hc⟩ := a₀.orbit.charge a₀.peak (by omega)
    (A:=A) rfl rfl
  rw [←a₀.count] at hc
  refine ⟨A,_,B,_,a₀.orbit,(by omega),a₀.peak.2.1,rfl,rfl,?_,hc,rfl⟩
  subst B
  funext i;apply propext
  constructor
  · rintro ⟨j,⟨u,hu,rfl⟩,rfl⟩
    rwa [hf _ hu.1]
  intro h
  exact ⟨_,⟨_,h,rfl⟩,hf _ h.1⟩

def depths (C : WalkList n) (A I B : VSet n) :=
  diffV (verts C) (unionV A (unionV I B))


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp


theorem counts :
    card (unionV I B)=p+w ∧ card (depths C A I B)+2*p+w=C.length ∧ w≤p := by
  have he := sp.cost
  have hh := sp.breaks
  have h : unionV I B=unionV B (diffV I B) := by
    funext i;apply propext;simp only [unionV,diffV];grind
  have hi : card (unionV I B)=p+w := by
    rw [h,sizeDisjoint (fun _ hx hy => hy.2 hx),he.right,hh]
  have ht := cardSubtract (onUnion he.inA (onUnion he.inI he.inJ))
  rw [sizeDisjoint (show apart A (unionV I B) from
    fun _ hx hx' => hx'.elim (he.leftGap _ hx) (he.rightGap _ hx)),hi,he.marks,
    cardList sp.turn.best.1.2.1] at ht
  have := cardMono (diff_in I B)
  have := he.left
  unfold depths;omega

theorem residual : runs f (depths C A I B)≤w := by
  apply Nat.le_trans sp.turn.breakComplement
  unfold runs
  have hi : inside (diffV (forward f (unionV A (unionV I B))) (unionV A (unionV I B)))
      (diffV (forward f I) (forward f B)) := by
    rintro i ⟨⟨j,hj,rfl⟩,h⟩
    have h₀ : ¬forward f B (f j) := by rw [sp.behind];exact fun ht=>h (.inl ht)
    refine ⟨?_,h₀⟩
    rcases hj with hj|hj|hj
    · exact False.elim (h (.inr (.inl (by rw [sp.ahead];exact ⟨_,hj,rfl⟩))))
    · exact ⟨_,hj,rfl⟩
    exact False.elim (h₀ ⟨_,hj,rfl⟩)
  rw [←sp.breaks]
  exact Nat.le_trans (cardMono hi) (sp.turn.shiftOff sp.cost.inI B)

theorem edgeRuns : runs f (diffV (verts C) (unionV I (forward f I)))≤w := by
  apply Nat.le_trans sp.turn.breakComplement
  unfold runs
  have hi : inside (diffV (forward f (unionV I (forward f I))) (unionV I (forward f I)))
      (diffV (forward f (forward f I)) (forward f A)) := by
    rintro i ⟨⟨j,hj,rfl⟩,h⟩
    refine ⟨?_,fun ht => h (.inl (sp.ahead.symm ▸ ht))⟩
    rcases hj with hj|hj
    · exact False.elim (h (.inr ⟨_,hj,rfl⟩))
    exact ⟨_,hj,rfl⟩
  apply Nat.le_trans (cardMono hi)
  apply Nat.le_trans (sp.turn.shiftOff (sp.turn.arcIn sp.cost.inI) A)
  rw [←sp.behind,←sp.breaks]
  exact sp.turn.shiftOff sp.cost.inI B

theorem flipped (hp : Peak G (allV n) C x) :
    ∃ P g, C.Perm P ∧ Spine G P x g A B I p w := by
  obtain ⟨P,g,og,he,hgf,hfg⟩ := sp.turn.back
  have hh : Peak G (allV n) P x := by
    refine ⟨trivial,fun hv => sp.out (he.mem_iff.mpr hv),?_⟩
    rw [←permSupport he];exact hp.2.2
  have ha : A=into G (verts P) x := by rw [←permSupport he,sp.anchor]
  have hI : forward g I=A := by
    rw [sp.ahead]
    funext i;apply propext
    constructor
    · rintro ⟨u,⟨j,hj,rfl⟩,rfl⟩
      rwa [hgf _ (sp.cost.inA _ hj)]
    intro h;exact ⟨_,⟨_,h,rfl⟩,hgf _ (sp.cost.inA _ h)⟩
  have hb : B=forward g A := by
    rw [←sp.behind]
    funext i;apply propext
    constructor
    · intro h;exact ⟨_,⟨_,h,rfl⟩,hgf _ (sp.cost.inJ _ h)⟩
    rintro ⟨u,⟨j,hj,rfl⟩,rfl⟩
    rwa [hgf _ (sp.cost.inJ _ hj)]
  have hl : 4≤P.length := he.length_eq ▸ sp.wide
  refine ⟨P,g,he,og,hl,hh.2.1,ha,hb,hI,?_,?_⟩
  · obtain ⟨f',I',hI',hff,_,hr⟩ := og.charge hh hl ha hb
    have hm : I'=I := by
      -- The predecessor set is uniquely determined by its successor set.
      have hi : forward g I'=A := by
        rw [hI']
        funext i;apply propext
        constructor
        · rintro ⟨u,⟨j,hj,rfl⟩,rfl⟩
          rwa [hff _ (hr.inA _ hj)]
        intro h;exact ⟨_,⟨_,h,rfl⟩,hff _ (hr.inA _ h)⟩
      have hs : inside I (verts P) := by rw [←permSupport he];exact sp.cost.inI
      apply insideEq
      · intro i hv
        obtain ⟨j,hj,h⟩ := show forward g I (g i) by rw [hI,←hi];exact ⟨_,hv,rfl⟩
        rwa [og.inject (hr.inJ _ hv) (hs _ hj) h.symm]
      rw [hr.right,sp.cost.marks,sp.cost.left];omega
    rw [hm,sp.cost.marks] at hr;exact hr
  rw [reverseGap (sp.cost.right.trans sp.cost.left.symm),sp.breaks]

theorem entered (hy : y∉C) :
    card (into G I y)≤1 ∧ (0<card (into G I y) →
      2*card (into G (verts C) y)+2*p≤C.length+w+2) := by
  by_cases h : 0<card (into G I y)
  · obtain ⟨i,hi,he⟩ := cardPos h
    obtain ⟨ht,hj⟩ := sp.turn.flankHit sp.anchor sp.ahead sp.out hy sp.wide
      rfl ⟨sp.cost.inI _ hi,he⟩ hi
    have hm : card (into G I y)≤1 := by
      apply Nat.lt_succ_iff.mp
      apply Nat.lt_of_not_ge;intro hp
      obtain ⟨u,v,hu,hv,hn⟩ := twoVerts hp
      exact hn ((ht _ ⟨sp.cost.inI _ hu.1,hu.2⟩ hu.1).trans
        (ht _ ⟨sp.cost.inI _ hv.1,hv.2⟩ hv.1).symm)
    refine ⟨hm,fun _ => ?_⟩
    let L := diffV (verts C) (unionV I (forward f I))
    have hu : inside (into G (verts C) y) (unionV (into G L y) (into G I y)) := by
      intro j h
      by_cases h' : I j
      · exact .inr ⟨h',h.2⟩
      exact .inl ⟨⟨h.1,fun h'' => h''.elim h' (hj _ h)⟩,h.2⟩
    have hi : apart I (forward f I) := by
      rintro u h ⟨v,hv,rfl⟩
      exact sp.cost.clean _ _ hv h (sp.turn.beside (sp.cost.inI _ hv))
    have hh := cardSubtract (onUnion sp.cost.inI (sp.turn.arcIn sp.cost.inI))
    rw [sizeDisjoint hi,sp.turn.arcSize sp.cost.inI,sp.cost.left,cardList sp.turn.best.1.2.1] at hh
    have := Nat.le_trans (cardMono hu) (cardJoin _ _)
    have := sp.turn.contactRuns (Y:=L) sp.wide trivial hy (diff_in _ _)
    have := sp.edgeRuns
    unfold L at *;omega
  omega


theorem flagged (hp : Peak G (allV n) C x) (hy : y∉C) :
    card (into G I y)≤1 ∧ card (into G (unionV I B) y)≤2 ∧
      (0<card (into G (unionV I B) y) →
      2*card (into G (verts C) y)+2*p≤C.length+w+2) := by
  obtain ⟨P,g,he,sp'⟩ := sp.flipped hp
  have hl := sp.entered hy
  have hr := sp'.entered (fun h => hy (he.mem_iff.mpr h))
  rw [←permSupport he,←he.length_eq] at hr
  have hi : inside (into G (unionV I B) y) (unionV (into G I y) (into G B y)) :=
    fun _ h => h.1.elim (fun h' => .inl ⟨h',h.2⟩) (fun h' => .inr ⟨h',h.2⟩)
  have := Nat.le_trans (cardMono hi) (cardJoin _ _)
  omega

theorem positive (hp : 0<p) (hc : 2*p<C.length) : 0<w := by
  obtain ⟨Q,g,og,he,hgf,hfg⟩ := sp.turn.back
  have hh : forward g A=B := by
    rw [←sp.behind]
    funext i;apply propext
    constructor
    · rintro ⟨u,⟨j,hj,rfl⟩,rfl⟩
      rwa [hgf _ (sp.cost.inJ _ hj)]
    intro h;exact ⟨_,⟨_,h,rfl⟩,hgf _ (sp.cost.inJ _ h)⟩
  rw [←sp.breaks]
  exact gapPresent sp.turn sp.cost.inA sp.ahead hh.symm hfg
    (by rwa [sp.cost.marks]) (by rwa [sp.cost.marks])

end Spine

end
end MixedForest
