import MixedForest.FreeAfter

/-! # A single missing spoke on the alternating cycle -/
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

theorem afterBanElse (hr : rainbow c G) (hx : ¬S x)
    (hi : S i) (hj : S j) (he : adj G i j) (hv : adj G u x)
    (hn : ¬adj (EvenForest.discard c G [a]) u x) :
    adj (EvenForest.discard c G [a]) i j := by
  obtain ⟨e,he,h⟩ := he
  obtain ⟨l,hl,h'⟩ := hv
  have ha : c l=a := by
    apply Classical.byContradiction; intro hh
    exact hn ⟨l,hl,h',by simpa using hh⟩
  refine ⟨e,he,h,?_⟩
  intro hb
  have ho := repInject hr h h' ((List.mem_singleton.mp hb).trans ha.symm)
  have hh := edgeEnds he hi hj
  rw [ho] at hh
  have := pairVertices hl
  unfold endsIn at hh;grind


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem alternatingRim (hl : C.length=2*p) :
    I=B ∧ (∀ i,A i → middleRows I B (f i)) ∧
    (∀ i,A i → A (f (f i))) ∧ ∀i,A i → ∃u,A u ∧ f (f u)=i := by
  have hh : I=B := by
    refine insideEq ?_ (by rw [sp.cost.left,sp.cost.right];omega)
    intro a ha;apply Classical.byContradiction;intro hn
    have := hallCardPos (show diffV I B a from ⟨ha,hn⟩)
    rw [sp.breaks] at this;have := sp.counts;omega
  have ht (i) (hi : A i) : I (f i) := by rw [sp.ahead];exact ⟨_,hi,rfl⟩
  refine ⟨hh,fun i hi => ⟨ht i hi,hh ▸ ht i hi⟩,?_,?_⟩
  · intro i hi
    have ha : B (f i) := hh ▸ ht i hi
    rw [←sp.behind];exact ⟨_,ha,rfl⟩
  intro i hi
  rw [←sp.behind,←hh,sp.ahead] at hi
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := hi
  exact ⟨u,hu,he⟩

theorem alternatingRows (hp : 5≤p) (hl : C.length=2*p)
    (hv : V x) (hr : inside (middleRows I B) V)
    (ht : rainbow c G) (a : Nat) :
    (∀ i,A i → 2≤card (into (EvenForest.discard c G [a]) V i)) ∧
      TwoPartners (EvenForest.discard c G [a]) A V := by
  let H := EvenForest.discard c G [a]
  have hh := colorTrim ht a
  obtain ⟨_,hR,hf,hb⟩ := sp.alternatingRim hl
  have hw : 4<C.length := by omega
  constructor
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := hb i hi
    have hc := sp.cost.inA u hu
    have hd := sp.turn.step hc
    have he := sp.turn.step hd
    have h₁ : x≠f u := fun e => sp.out (e.symm ▸ hd)
    have h₂ : x≠f (f (f u)) := fun e => sp.out (e.symm ▸ sp.turn.step he)
    have h₃ : f u≠f (f (f u)) := sp.turn.noCoincide hc (a:=1) (d:=3) (by decide) (by omega)
    have hs := threeMembers (S:=into G V (f (f u)))
      ⟨hv,sp.toWitness hi⟩ ⟨hr _ (hR _ hu),adjSym (sp.turn.beside hd)⟩
      ⟨hr _ (hR _ hi),sp.turn.beside he⟩ h₁ h₂ h₃
    have := trimDegree hh V (f (f u));omega
  intro i hi j _
  by_cases ha : adj H i x
  · have h₁ := cardMono (show inside A (into G A x)
      from fun _ h => ⟨h,adjSym (sp.toWitness h)⟩)
    have h₂ := trimDegree hh A x
    rw [sp.cost.marks] at h₁
    exact mateBySize hv ha (show 3≤card (into H A x) by unfold H;omega) j
  obtain ⟨u,hu,rfl⟩ := hb i hi
  have hc := sp.cost.inA u hu
  have he := sp.turn.step hc
  have hz := sp.turn.step he
  have hr' (z) (h : z∈C) : adj H z (f z) :=
    afterBanElse ht (S:=verts C) sp.out h (sp.turn.step h) (sp.turn.beside h) (sp.toWitness hi) ha
  by_cases he' : u=j
  · have h₁ : f (f (f (f u)))≠j := by
      rw [←he'];exact sp.turn.noReturn hc (k:=4) (by decide) hw
    have h₂ : f (f (f (f u)))≠f (f u) := sp.turn.noReturn hz (k:=2) (by decide) (by omega)
    exact ⟨_,⟨⟨hf _ hi,h₁⟩,h₂⟩,_,⟨hr _ (hR _ hi),hr' _ hz⟩,hr _ (hR _ hi),
      adjSym (hr' _ (sp.turn.step hz))⟩
  have h₁ : u≠f (f u) := (sp.turn.noReturn hc (k:=2) (by decide) (by omega)).symm
  exact ⟨_,⟨⟨hu,he'⟩,h₁⟩,_,⟨hr _ (hR _ hu),adjSym (hr' _ he)⟩,hr _ (hR _ hu),hr' _ hc⟩
end Spine

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem biggerRow (hp : p=b+1) (hd : C.length=2*p)
    (_hz : z∉C) (hz' : z≠x) :
    ∃ y,W y ∧ y≠x ∧ y≠z ∧ 2≤card (into G A y) := by
  obtain ⟨hh,hc,hn,_,hf⟩ := (h.spareTable hp).1
  have he := (hf hd).2
  have hl := h.lengths
  have hx := h.chosen (by omega)
  have hw := h.trace.counts
  have ha := h.spareConfined hp
  apply Classical.byContradiction;intro h'
  let K := verts [z,x]
  let T := within W K
  have hi : inside T W := within_in _ _
  have hb := contactsMax (G:=G) (k:=1)
    (show apart (diffV W T) (verts C) from fun _ h' => h.separation _ h'.1) (by
      intro i hv
      have hv' : i≠z ∧ i≠x := by
        have hm : ¬K i := fun h => hv.2 ⟨hv.1,h⟩
        simpa [K,verts] using hm
      have h₁ := (h.trace.flagged h.peak (h.separation _ hv.1)).2.2
      by_cases ht : card (into G (unionV I B) i)=0
      · rw [h.trace.clearMarks ha hv.1 ht]
        exact Nat.le_of_not_gt (fun ht => h' ⟨i,hv.1,hv'.2,hv'.1,ht⟩)
      have := h₁ (by omega);omega)
  have hs := contactsMax (G:=G) (k:=p) (show apart T (verts C)
    from fun _ h' => h.separation _ h'.1) (fun _ h' => h.top h'.1)
  have hK : card T≤2 := by
    apply Nat.le_trans (cardMono (show inside T K from fun _ h => h.2))
    rw [cardList (show [z,x].Nodup by simpa using hz')];exact Nat.le_refl _
  have hf' := Nat.mul_le_mul_left (p-1) hK
  have ha' : p*card T=(p-1)*card T+card T := by
    conv => lhs;lhs;rw [show p=p-1+1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  have h₁ := cardSubtract hi
  have h₂ := contacts_split G hi h.separation
  have h₃ := h.band.cost W (fun _ h => h) (hallCardPos hx)
  have h₄ := h.lift.external
  have h₅ := h.reservePrice (by omega)
  have h₆ := h.price.2
  have h₇ : (n-C.length)*(d+1)=(d+1)*card W+(d+1)*card (outside S) := by
    rw [Nat.mul_comm,←Nat.mul_add,show n-C.length=card W+card (outside S) by omega]
  have h₈ : (n-C.length-2)*(2*p)+4*p=2*(p*(n-C.length)) := by
    rw [Nat.mul_comm _ (2*p),show 4*p=2*p*2 by omega,←Nat.mul_add,
        Nat.sub_add_cancel (by omega),Nat.mul_assoc]
  unfold circleAllowance comparisonRoom at he
  omega
end LastScene

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem spareAlternates (hp : p=b+1) (hd : C.length=2*p) : False := by
  obtain ⟨hh,hc,hn,_⟩ := (h.spareTable hp).1
  have hl := h.lengths
  have hw := h.trace.counts
  obtain ⟨z,hz,hzx,hz'⟩ : ∃z,z∉C ∧ z≠x ∧
      (∀i,W i → ¬highRow G (verts C) i → W z ∧ ¬highRow G (verts C) z) := by
    by_cases ht : ∃i,W i ∧ ¬highRow G (verts C) i
    · obtain ⟨z,hz,hz'⟩ := ht
      refine ⟨z,h.separation _ hz,?_,fun _ _ _ => ⟨hz,hz'⟩⟩
      rintro rfl;apply hz';unfold highRow
      rw [←h.count];omega
    obtain ⟨z,hz,h',_⟩ := moreThanTwoRows
      (show 3≤card (outside (verts C)) by have := cardOutside (verts C);omega) x x
    exact ⟨z,hz,h',fun i hi hh => (ht ⟨i,hi,hh⟩).elim⟩
  obtain ⟨y,hy,hyx,hyz,hy'⟩ := h.biggerRow hp hd hz hzx
  let K := verts [z,y]
  have hk : apart K (verts C) := by
    intro i hi; simp [K,verts] at hi
    rcases hi with rfl|rfl
    · exact hz
    · exact h.separation _ hy
  have hK : card K=2 := cardList (show [z,y].Nodup by simpa using Ne.symm hyz)
  have hA : apart K A := fun _ he h' => hk _ he (h.trace.cost.inA _ h')
  let V := freeAfter A K
  have ho : card V+2=n-p := by
    have := freeAfterSize hA;rw [h.trace.cost.marks,hK] at this;unfold V;omega
  have he : n-C.length+(p-w) ≤ card (within (regularPool C I B) V)+2 := by
    have hu := cardAfter (regularPool C I B) K
    rw [h.trace.poolSize] at hu
    have := cardMono (show inside (diffV (regularPool C I B) K) (within (regularPool C I B) V)
      from fun i h' => ⟨h'.1,h.trace.poolAway i h'.1,h'.2⟩)
    omega
  have hv : V x := ⟨fun h' => h.trace.out (h.trace.cost.inA _ h'),
    by simp [K,verts,Ne.symm hzx,Ne.symm hyx]⟩
  have hm : inside (middleRows I B) V := fun i hi =>
    ⟨h.trace.poolAway i (.inr hi),fun hi' => hk i hi' (h.trace.cost.inI i hi.1)⟩
  let a := col c z y
  let H := EvenForest.discard c G [a]
  have hr := h.lift
  have hg := rainbowSub hr.full.1 hr.lift
  have ht := colorTrim hg a
  have h' := trimDegree ht A y
  obtain ⟨i,hi,hi'⟩ := cardPos (show 0<card (into H A y) by unfold H;omega)
  obtain ⟨R',hr',ha,hb⟩ := prescribe hr.full (L:=[(z,y)]) (by simpa using Ne.symm hyz) (by simp)
  have hs : subgraph H R' := fun _ h' => hb _ ⟨hr.lift _ h'.1,h'.2⟩
  obtain ⟨hf,hd'⟩ := h.trace.alternatingRows hh hd hv hm hg a
  refine h.toNoPairCase.shortStart h.multiple hr' hs rfl (ha (z,y) (by simp))
    hi (carryAdj hs hi') (h.trace.cost.marks.trans hp) hA hf hd' ?_
  rw [h.trace.cost.marks]
  refine h.spareFull hp hd ht hv he ho hm ?_
  intro i hi hi'
  exact ⟨z,(hz' _ hi hi').1,fun hv => hv.2 (by simp [verts]),(hz' _ hi hi').2⟩

theorem noSpare (hp : p=b+1) : False := by
  have := h.lengths
  rcases (show C.length=2*p ∨ 2*p<C.length by omega) with hh|hh
  · exact h.spareAlternates hp hh
  exact h.spareBroken hp hh
end LastScene

def EqualExclusion : Prop :=
  ∀ {n F q b η} {c : Coloring n} {𝒯 G C R S W x f d A I B w L r},
    LastScene c F q b η 𝒯 G C R S W x f b d A I B w L r → False

theorem classification_iff_equal : MixedClassification ↔ EqualExclusion := by
  rw [classification_iff_last]
  constructor
  · intro hh n F q b η c 𝒯 G C R S W x f d A I B w L r h;exact hh h
  intro hh n F q b η c 𝒯 G C R S W x f p d A I B w L r h
  have := h.large;have := h.narrow
  rcases (show p=b ∨ p=b+1 by omega) with hv|hv
  · subst p;exact hh h
  exact h.noSpare hv

end
end MixedForest
