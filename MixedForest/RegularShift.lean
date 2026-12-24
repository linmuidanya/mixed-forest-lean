import MixedForest.RotateBill

/-! # Moving a second full row into a regular gap -/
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
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem replaceRegular (hy : wholeRows G C W b y) (hne : x≠y)
    (hi : A i) (hy₁ : adj G y i) (hy₂ : adj G y (f (f i)))
    (hf : b≤card (into G (verts C) (f i))) :
    ∃ P g, Contour c F q b η 𝒯 G P R S (diffV S (verts P)) x g b d ∧
        P.length=C.length ∧ verts P=plusRoot (without (verts C) (f i)) y ∧
        (∀ j,j∈C → j≠i → j≠f i → f j=g j) ∧ A=into G (verts P) x := by
  have hi' := h.trace.cost.inA _ hi
  have hI : I (f i) := by rw [h.trace.ahead];exact ⟨_,hi,rfl⟩
  have hY := h.separation _ hy.1
  obtain ⟨P,hP,hh,he,g,hg,hs⟩ := h.orbit.displaceSteps hi' trivial hY hy₁ hy₂
  have hX : x∉P := by
    change ¬verts P x
    rw [he];exact fun hx => h.trace.out (hx.resolve_left hne).1
  have hxy : inside A (into G (verts P) x) := by
    intro z hz
    have hn : z≠f i := fun e => h.trace.cost.leftGap _ (e ▸ hz) hI
    exact ⟨by rw [he];exact .inr ⟨h.trace.cost.inA _ hz,hn⟩,adjSym (h.trace.toWitness hz)⟩
  have heq : A=into G (verts P) x := by
    apply insideEq hxy
    rw [h.trace.cost.marks,h.count]
    exact h.peak.2.2 P hP x trivial hX
  have hm : countIn G (verts P)≤countIn G (verts C) := by
    have hp : verts P y := by rw [he];exact .inl rfl
    have hd : card (into G (verts P) y)≤card (into G (verts C) y) := by
      apply cardMono
      rintro z ⟨hz,hz'⟩
      rw [he] at hz
      exact ⟨(hz.resolve_left (adjNe hz').symm).1,hz'⟩
    have hv : without (verts P) y=without (verts C) (f i) := by
      rw [he];exact rootDrop (fun ht => hY ht.1)
    have hx := intoEq G (show verts C (f i) from h.orbit.step hi')
    rw [intoEq G hp,hy.2] at hd
    rw [eraseCount G (verts P) y,hv,eraseCount G (verts C) (f i)]
    omega
  have hsw : ShortWindow c F q b η 𝒯 G P :=
    ⟨h.toNoPairCase,h.repr,h.tight,hP,hh ▸ h.lower,hh ▸ h.upper⟩
  refine ⟨P,g,⟨hsw,h.main,?_,rfl,h.lift,by rw [hh];exact h.height,
    ⟨trivial,hX,?_⟩,?_,hg,by rw [←heq,h.trace.cost.marks]⟩,hh,he,hs,heq⟩
  · rw [he]
    have hw := hy.1;rw [h.extra] at hw
    rintro z (rfl|hz)
    · exact hw.1
    exact h.onMain _ hz.1
  · rw [←heq,h.trace.cost.marks,h.count];exact h.peak.2.2
  exact fun Q z hu hv => Nat.le_trans hm (h.least Q z hu hv)

theorem middleExtra (hy : wholeRows G C W b y) (hne : x≠y)
    (hi : A i) (hb : B (f i)) (hy₁ : adj G y i) (hy₂ : adj G y (f (f i)))
    (hf : b≤card (into G (verts C) (f i))) :
    card (into G (depths C A I B) (f i)) ≤ 1 := by
  obtain ⟨P,g,ch,hl,he,hs,ha⟩ := h.replaceRegular hy hne hi hy₁ hy₂ hf
  obtain ⟨A',I',B',w',L',r',sc⟩ := ch.selectCut
  have hA : A'=A := sc.trace.anchor.trans ha.symm
  subst A'
  have h' : Roof c F q b η 𝒯 G P R S (diffV S (verts P)) x g d A I' B' w' L' r' :=
    ⟨⟨sc,h.multiple,h.evens,h.few,h.little,Nat.le_refl _,Nat.le_succ _⟩,by rw [hl];exact h.high⟩
  have hi' := h.trace.cost.inA _ hi
  have hI : I (f i) := by rw [h.trace.ahead];exact ⟨_,hi,rfl⟩
  have hj : f i∉P := by
    change ¬verts P (f i)
    have hn : f i≠y := fun e => h.separation _ hy.1 (e ▸ (h.orbit.step hi'))
    rw [he];simp [plusRoot,without,hn]
  have ht := h'.oneOutside hj
  apply Nat.le_trans _ (Nat.le_trans ht (Nat.min_le_left _ _))
  apply intoMono
  have h₁ : A (f (f i)) := by rw [←h.trace.behind];exact ⟨_,hb,rfl⟩
  obtain ⟨D,g',og,hm,_,hback⟩ := h.orbit.back
  intro z hz
  have hzA : ¬A z := fun hv => hz.2 (.inl hv)
  have hzI : ¬I z := fun hv => hz.2 (.inr (.inl hv))
  have hzi : z≠f i := fun heq => hzI (heq.symm ▸ hI)
  have hzP : verts P z := by rw [he];exact .inr ⟨hz.1,hzi⟩
  refine ⟨hzP,?_⟩
  rintro (hz'|hz'|hz')
  · exact hzA hz'
  · rw [h'.trace.ahead] at hz'
    obtain ⟨a,ha,haz⟩ := hz'
    have hd : g' z∈C := hm.mem_iff.mpr (og.step (hm.mem_iff.mp hz.1))
    have h₁' := hback z hz.1
    have hn : g' z≠f i := fun e => hzA (h₁' ▸ (e.symm ▸ h₁))
    have ht' : g' z≠i := fun e => hzi (h₁'.symm.trans (congrArg f e))
    have h₂ := hs _ hd ht' hn
    have hd' : g' z∈P := by change verts P _;rw [he];exact .inr ⟨hd,hn⟩
    have ha' := h'.orbit.inject hd' (h'.trace.cost.inA _ ha) (h₂.symm.trans (h₁'.trans haz.symm))
    apply hzI;rw [h.trace.ahead];exact ⟨g' z,ha'.symm ▸ ha,h₁'⟩
  have ht' : A (g z) := by rw [←h'.trace.behind];exact ⟨_,hz',rfl⟩
  rw [←hs _ hz.1 (fun heq => hzA (heq.symm ▸ hi)) hzi] at ht'
  exact h.trace.notNext hz.1 (fun hv => hz.2 (.inr (.inr hv))) ht'


theorem outerTotal (y : Fin n) (hl : subgraph H G) :
    card (into H (verts C) y) ≤ card (into H A y)+
      (card (into G (depths C A I B) y)+card (into G (unionV I B) y)) := by
  rw [intoSplit H y h.trace.cost.inA]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (cardJoin _ _)
  apply cardMono; rintro z ⟨⟨hz,hn⟩,he⟩
  have he' := carryAdj hl he
  by_cases hs : unionV I B z
  · exact .inr ⟨hs,he'⟩
  exact .inl ⟨⟨hz,fun h => h.elim hn hs⟩,he'⟩

theorem fullClear (hy : wholeRows G C W b y) (hp : 1+(C.length-2*b+w)/2<b) :
    card (into G (unionV I B) y)=0 ∧ card (diffV A (into G A y))≤1 := by
  have ht := h.separation _ hy.1
  have hn : card (into G (unionV I B) y)=0 := by
    have hu := (h.trace.flagged h.peak ht).2.2;have := hy.2;omega
  have hv := h.outerTotal y (H:=G) (fun _ h => h)
  have := h.oneOutside ht
  have := cardSubtract (show inside (into G A y) A from fun _ hi => hi.1)
  have := hy.2;have := h.trace.cost.marks
  exact ⟨hn,by omega⟩

theorem regularAllowance (hu : deepMax b C.length w=2) (hl : subgraph H G) :
    ∃ T : VSet n,card T≤2 ∧ ∀ i,middleRows I B i → ¬T i →
      card (into H A i)+2≤b → card (into H (diffV (verts C) I) i)+1≤b := by
  obtain ⟨a,z,ha,hz,haz⟩ := twoVerts (h.wholeTwo hu)
  obtain ⟨y,hy,hn⟩ : ∃ y,wholeRows G C W b y ∧ x≠y := by
    by_cases hv : x=a
    · exact ⟨z,hz,hv.symm ▸ haz⟩
    exact ⟨a,ha,hv⟩
  have lim := h.limits
  have hp : 1+(C.length-2*b+w)/2<b := by
    unfold deepMax at hu
    have := h.rotationBounds (by omega) (by omega);omega
  have he := (h.fullClear hy hp).2
  let X := diffV A (into G A y)
  obtain ⟨P,g,_,_,hbk,_⟩ := h.orbit.back
  refine ⟨unionV (forward f X) (forward g X),?_,?_⟩
  · have := cardJoin (forward f X) (forward g X)
    have := sendCard X f;have := sendCard X g
    change card X≤1 at he;omega
  intro j hm ht hm'
  by_cases hx : b≤card (into G (verts C) j)
  · have hj := hm.1
    rw [h.trace.ahead] at hj
    obtain ⟨i,hi,rfl⟩ := hj
    have hy₁ : adj G y i := by
      apply Classical.byContradiction;intro he
      exact ht (.inl ⟨_,⟨hi,fun h => he h.2⟩,rfl⟩)
    have hy₂ : adj G y (f (f i)) := by
      have hi' : A (f (f i)) := by rw [←h.trace.behind];exact ⟨_,hm.2,rfl⟩
      apply Classical.byContradiction;intro he
      exact ht (.inr ⟨_,⟨hi',fun h => he h.2⟩,hbk _ (h.trace.cost.inI _ hm.1)⟩)
    have := h.middleExtra hy hn hi hm.2 hy₁ hy₂ hx
    have := h.trace.centralLoss hl hm
    have := fewerInto (depths C A I B) (f i) hl
    omega
  have := fewerInto (verts C) j hl
  have := intoMono H j (diff_in (verts C) I)
  omega

end Roof

end
end MixedForest
