import MixedForest.OrdinaryStack

/-! # Pricing two simultaneously exposed rows -/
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

structure ExposedFold (G : Graph n) (Z A B : VSet n) (a : Nat) (J : List Nat) : Prop where
  positive : 1≤a
  first : Tiles G A [2*a+2]
  rest : Tiles G B J
  disjoint : apart A B
  off : apart Z (unionV A B)
  protects : ∀ x y, Z x → Z y → x≠y →
    ¬Packs G (addTwoRows (unionV A B) x y) (2::(2*a+1)::J)

theorem SingleFold.exposed (h : SingleFold c G W A B a J) :
    ExposedFold G W A B a J :=
  ⟨h.positive,h.folded,h.others,h.split,by rw [h.rows];intro i h hi;exact h hi,
    fun _ _ _ _ _ hp => h.no (hp.rainbowCopy h.full)⟩

namespace ExposedFold
variable (h : ExposedFold G Z A B a J)
include h

theorem stack : TestedStack G Z B J := by
  obtain ⟨P,hp,hl,-⟩ := h.first.first (by omega)
  have ha : Packs G A [2*a+1] := Packs.fromLong ⟨P,hp,hl⟩ (by simp) (by simp)
  refine ⟨fun i hi hj => h.off i hi (.inr hj),h.rest,?_⟩
  intro x y hx hy hn ht
  have hd : apart A (addTwoRows B x y) := by
    intro i hi hv
    rcases hv with hh|rfl|rfl
    · exact h.disjoint _ hi hh
    · exact h.off _ hx (.inl hi)
    exact h.off _ hy (.inl hi)
  apply h.protects x y hx hy hn
  apply ((ha.append ht hd).perm (List.Perm.swap ..)).mono
  intro i hi;rcases hi with hi|(hi|hi)
  · exact .inl (.inl hi)
  · exact .inl (.inr hi)
  exact .inr hi

theorem separated : noCross G Z Z := by
  intro i j hi hj he
  have hq := h.stack
  have hp := Packs.single (path2 (G:=G) (S:=fun z => z=i ∨ z=j) (.inl rfl) (.inr rfl) he) rfl
  exact hq.test i j hi hj (adjNe he) ((hp.append h.rest.1
    (by intro x hx h';rcases hx with rfl|rfl
        · exact hq.apart' _ hi h'
        exact hq.apart' _ hj h')).mono (by intro x hx;exact Or.symm hx))

theorem boundAt (hz : 2≤card Z) (hx : Z x) : card (into G A x)<a := by
  obtain ⟨P,hp,hl,he⟩ := h.first.first (by omega)
  have hs : inside A (plusRoot A x) := fun _ ha => .inr ha
  have ha : ¬A x := fun ha => h.off _ hx (.inl ha)
  have hb : ¬B x := fun hb => h.off _ hx (.inr hb)
  have hh : ¬Packs G (plusRoot A x) [2*a+1,2] := by
    intro hh
    have hv := hh.append h.rest.1 (by
      intro i hi hj;rcases hi with rfl|hi
      · exact hb hj
      exact h.disjoint _ hi hj)
    have hr : Packs G (plusRoot (unionV A B) x) (2::(2*a+1)::J) :=
      (hv.perm (List.Perm.swap ..)).mono (by intro i hi;unfold plusRoot unionV at *;grind)
    obtain ⟨i,j,hi,hj,hij⟩ := twoVerts hz
    obtain ⟨y,hy,hn⟩ : ∃ y, Z y ∧ x≠y := by
      by_cases he : x=i
      · exact ⟨j,hj,by rwa [he]⟩
      exact ⟨i,hi,he⟩
    exact h.protects _ _ hx hy hn (hr.mono (by intro z hv;unfold plusRoot at hv;unfold addTwoRows;grind))
  have hu : x∉P := fun hi => ha (he ▸ hi : A x)
  have hn := localGuard (Or.inl rfl : plusRoot A x x)
    (pathWiden hp hs) h.positive hl hu hh
  exact Nat.lt_of_le_of_lt (hitsInto (G:=G) (x:=x) (P:=P)
    (show inside A (verts P) by rw [he];exact fun _ hi => hi)) hn

theorem price (hj : ∀ i∈J, 2≤i) (hz : 3≤card Z) :
    contacts G Z (unionV A B) ≤ (a-1+matchingBudget J)*card Z := by
  have hh := h.stack.mean hj hz
  have ha : inside A (unionV A B) := fun _ hi => .inl hi
  have he : diffV (unionV A B) A=B := by
    have := h.disjoint
    funext i;apply propext;unfold diffV unionV;unfold apart at this;grind
  have hf : apart (unionV A B) Z := fun i hi hj => h.off i hj hi
  have hm := contactsMax (G:=G) (k:=a-1) (A:=Z) (B:=A)
    (fun i hi hj => h.off i hi (.inl hj)) (by intro i hi;have := h.boundAt (by omega) hi;omega)
  rw [contacts_comm,contacts_split G ha hf,he,contacts_comm,contacts_comm G B Z,Nat.add_mul]
  omega

end ExposedFold


/-- The two donors remain available until the path has been assigned.
No statement about the adjacency of the original hub set is needed. -/
theorem SingleFold.release (h : SingleFold c G W A B a J)
    (hh : J.Perm ((2*t+1)::F)) (hi : inside T B) (ht : Tiles G (diffV B T) F)
    (hx : W x) (hy : W y) (hc : ExchangeSites G T P U x y t) :
    ExposedFold G (diffV (unionV W T) U) A (diffV B T) a F := by
  have ha := h.sizes.2.1
  have hb := h.sizes.2.2
  have hm := h.split
  have hd : apart (unionV W T) (unionV A (diffV B T)) := by
    intro i h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact ha _ h₁ h₂
    · exact hb _ h₁ h₂.1
    · exact hm _ h₂ (hi _ h₁)
    exact h₂.2 h₁
  refine ⟨h.positive,h.folded,ht,fun _ h₁ h₂ => hm _ h₁ h₂.1,fun _ h₁ => hd _ h₁.1,?_⟩
  intro i j h₁ h₂ _ hp
  obtain ⟨Q,hq,hl⟩ := hc.unpin hx hy (fun _ h₁ h₂ => hb _ h₁ (hi _ h₂)) h₁.2 h₂.2
  have hz := (Packs.single hq hl).append hp (by
    intro z hz hh
    rcases hh with hh|rfl|rfl
    · exact hd _ hz.1 hh
    · exact hz.2.1 rfl
    exact hz.2.2 rfl)
  have he : (2*t+1)::2::(2*a+1)::F |>.Perm (2::(2*a+1)::J) :=
    (List.Perm.swap ..).trans (((List.Perm.swap ..).trans (hh.symm.cons _)).cons _)
  exact h.no ((hz.perm he).rainbowCopy h.full)

theorem payRemoved (hr : rep c G) (hu : card U=t)
    (hd : inside U T) (hz : inside (diffV T U) Z) (hs : outside U=unionV Z A)
    (ha : apart Z A) (hf : noCross G Z Z)
    (hp : contacts G (diffV T U) A ≤ k*card (diffV T U)) :
    UsesColors c ≤ countIn G (outside T) + splitValue n t + k*card (diffV T U) := by
  have hm : inside (diffV T U) (outside U) := fun _ hh => hh.2
  have he : diffV (outside U) (diffV T U)=outside T := by
    funext i;apply propext;unfold diffV outside;have := hd i;grind
  have hn : noCross G (diffV T U) (diffV T U) :=
    fun _ _ hi hj => hf _ _ (hz _ hi) (hz _ hj)
  have ht : inside A (outside T) := by
    intro i hi hh
    have : outside U i := by rw [hs];exact .inr hi
    exact ha _ (hz _ ⟨hh,this⟩) hi
  have hi : inside (outside T) (unionV Z A) := by
    rw [←hs]
    exact fun _ hh hu => hh (hd _ hu)
  have hc := splitRect G hm
  rw [he,hn.insideZero,Nat.zero_add,contacts_subset
    (A:=A) (h:=show apart (diffV T U) (outside T) from fun _ hh he => he hh.1)
    (by intro i j hg hj ha;exact (hi _ hj).resolve_left (fun h => hf _ _ (hz _ hg) h ha)) ht] at hc
  have hv := contactsAll G U
  rw [repSize hr] at hv
  have hk := contactsBound G (show apart (outside U) U from fun _ h hh => h hh)
  have hb := countCap G U
  have hq : chooseTwo (card U)+card (outside U)*card U=splitValue n t := by
    have hs := splitExact (b:=t) (n:=n) (by rw [←hu];exact cardLe _)
    have hj := twiceChoose t
    have hr' := twiceChoose (t+1)
    have hv := congrArg (t * ·) (cardOutside U)
    grind
  omega


theorem ExposedFold.shrink (h : ExposedFold G Z A B a J) (hs : inside U Z) :
    ExposedFold G U A B a J :=
  ⟨h.positive,h.first,h.rest,h.disjoint,fun _ hi => h.off _ (hs _ hi),
    fun _ _ hx hy => h.protects _ _ (hs _ hx) (hs _ hy)⟩

theorem SingleFold.cutCost (h : SingleFold c G W A B a J)
    (hh : J.Perm ((2*t+1)::F)) (hi : inside T B) (ht : Tiles G (diffV B T) F)
    (hx : W x) (hy : W y) (hc : ExchangeSites G T P U x y t)
    (hf : ∀ i∈F, 2≤i) (h₁ : 1≤t) :
    UsesColors c ≤ countIn G (outside (plusRoot T x)) + splitValue n t +
      (a-1+matchingBudget F)*(t+2) := by
  have he := h.release hh hi ht hx hy hc
  have hu := hc.inner
  have hd : inside U (plusRoot T x) := fun i h => .inr (hu _ h)
  have hz : inside (diffV (plusRoot T x) U) (diffV (unionV W T) U) := by
    intro i h;refine ⟨?_,h.2⟩;rcases h.1 with rfl|h
    · exact .inl hx
    exact .inr h
  have hs : outside U=unionV (diffV (unionV W T) U) (unionV A (diffV B T)) := by
    funext i;apply propext
    have ha := h.split i;have hb := hi i;have hm := hu i
    rw [h.rows];unfold outside diffV unionV;grind
  have hT : card T=2*t+1 := by
    have hh := (Tiles.ofPath hc.track).2
    rw [hc.spans] at hh
    simpa [hc.length] using hh.symm
  have ho : card (diffV (plusRoot T x) U)=t+2 := by
    have := cardSubtract hd;rw [hc.size,rootedCard hc.offx] at this;omega
  have hp := (he.shrink hz).price hf (by omega)
  have hp' := payRemoved h.full hc.size hd hz hs he.off he.separated hp
  rwa [ho] at hp'

end
end MixedForest
