import MixedForest.ClosingEdge

/-! # Closing the entire exact-cycle branch for lists with no orders two or three -/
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


theorem RimCase.oneUp (h : RimCase c F 1 b η G C x f p w μ E) : False := by
  have ht := h.oneOddSmall
  have hm := h.many
  have he := h.toNoPairCase.params.2.2.1
  have hl := h.length
  have hp := h.atCrossing
  have hL := missingEq G (verts C)
  rw [←h.loss,cardList h.orbit.best.1.2.1] at hL
  have hb : b=3 ∧ p=2 ∧ 29≤countIn G (verts C) ∨
      b=4 ∧ p=2 ∧ 47≤countIn G (verts C) ∨
      b=4 ∧ p=3 ∧ 42≤countIn G (verts C) := by
    rw [hl] at hL
    rcases show b=3 ∧ p=2 ∨ b=4 ∧ p=2 ∨ b=4 ∧ p=3 by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      simp [rimWidth] at hp
      simp [chooseTwo] at hL
      omega
  let A := into G (verts C) x
  let B := forward f A
  have ha : inside A (verts C) := fun _ hi => hi.1
  obtain ⟨g,J,hJ,hg,hg',hc⟩ := h.orbit.charge h.peak (by omega) (A:=A) (B:=B) rfl rfl
  subst J
  rw [←h.count] at hc
  let V := diffV B (forward g A)
  let U := diffV B V
  have hV : inside V B := fun _ hi => hi.1
  have hv := cardSubtract hV
  rw [hc.left] at hv
  have hu : card V+card U=p := hv
  have hw : 0<card V := gapPresent h.orbit ha rfl rfl hg
    (by unfold A;rw [←h.count];omega) (by unfold A;rw [←h.count];omega)
  obtain ⟨d,hd,hLo,hHi⟩ := h.trim rfl rfl hg hc (U:=U) rfl
  by_cases h₀ : card V=1
  · specialize hHi (by omega)
    rcases hb with ⟨e₁,e₂,_⟩|⟨e₁,e₂,_⟩|⟨e₁,e₂,_⟩
    · rw [e₂,show d=8 by omega,show chooseTwo 8=28 by decide] at hHi;omega
    · rw [e₂,show d=10 by omega,show chooseTwo 10=45 by decide] at hHi;omega
    · rw [e₂,show d=9 by omega,show chooseTwo 9=36 by decide] at hHi;omega
  by_cases h₃ : p=3
  · let T := diffV (verts C) B
    have hh : card T=8 := by
      unfold T
      have h' := cardSubtract hc.inI
      rw [hc.left,cardList h.orbit.best.1.2.1] at h'
      omega
    have h₁ := pairAverage (G:=G) (A:=V) (B:=T)
      (fun _ hi hm => hm.2 hi.1) (by omega) (m:=11) (by
        intro i j hi hj he
        have ha (z) : card (into G T z)≤card (into G (verts C) z) :=
          cardMono (fun _ hx => ⟨hx.1.1,hx.2⟩)
        rw [←show card (verts C)=11 by rw [cardList h.orbit.best.1.2.1];omega]
        exact Nat.le_trans (Nat.add_le_add (ha i) (ha j)) (hc.pair _ _ hi.1 hj.1 he))
    have h₂ := contactsMax (G:=G) (A:=U) (B:=T)
      (fun _ hi hm => hm.2 hi.1) (k:=3) (fun i hi => by
        have hx : forward g A i := Classical.byContradiction fun h' => hi.2 ⟨hi.1,h'⟩
        exact Nat.le_trans (cardMono (T:=into G (verts C) i) (fun _ hv => ⟨hv.1.1,hv.2⟩)) (by rw [←h₃];exact hc.regular i hi.1 hx))
    have h₄ := hc.remaining (w:=card V) rfl
    have h₅ := missingEq G T
    rw [hh, show chooseTwo 8=28 by decide] at h₅
    have h₆ := splitRect G hc.inI
    rw [hc.clean.insideZero,contacts_split G hV (cutApart (verts C) B)] at h₆
    change countIn G (verts C)=0+countIn G T+(contacts G V T+contacts G U T) at h₆
    change chooseTwo (card V)≤missing G T at h₄
    rcases show card V=2 ∨ card V=3 by omega with e|e
    · rw [e,show chooseTwo 2=1 by decide] at h₄;omega
    · rw [e,show chooseTwo 3=3 by decide] at h₄;omega
  have hs : p=2 := by omega
  have hd' := h.orbit.twoDirections h.peak.1 h.peak.2.1 (h.count.symm.trans hs) (by
    intro i hi hj
    have : U (f i) := by
      have hB : B (f i) := ⟨i,hi,rfl⟩
      have hJ : forward g A (f i) :=
        ⟨f (f i),⟨h.orbit.step (h.orbit.step hi.1),hj⟩,hg' _ (h.orbit.step hi.1)⟩
      exact ⟨hB,fun h' => h'.2 hJ⟩
    have := removeOneCard this
    omega)
  rcases show C.length=9 ∨ C.length=11 by omega with h'|h'
  · rw [h',show chooseTwo (9-4)=10 by decide] at hd';omega
  · rw [h',show chooseTwo (11-4)=21 by decide] at hd';omega


/-- The extremal internal cycle length N−2 is impossible at every integer
host through the first linear host. Both even-component flags are retained. -/
theorem exactCycleExclusion (h : NoPairCase c F q b η)
    (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hc : longestCycle G (allV n) C) : C.length+2≠F.sum := by
  intro he
  have hh := h.params
  obtain ⟨P,x,f,p,w,μ,E,hP⟩ := h.exact hi hf hc (by omega)
  by_cases h₀ : q=1
  · subst q;exact hP.oneUp
  exact hP.twoUp (by omega)

/-- This is the cycle window still needed for the no-pair, no-triple branch. -/
structure ShortWindow (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) : Prop extends NoPairCase c F q b η where
  repr : internalRep c 𝒯 G
  tight : crossCount c 𝒯+1≤𝒯.length
  best : longestCycle G (allV n) C
  lower : 2*b+2≤C.length
  upper : C.length≤2*b+q+1

theorem NoPairCase.window (h : NoPairCase c F q b η)
    (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hc : longestCycle G (allV n) C) : ShortWindow c F q b η 𝒯 G C := by
  obtain ⟨hl,hu⟩ := h.corridor hi hf hc
  have := h.params
  have := exactCycleExclusion h hi hf hc
  exact ⟨h,hi,hf,hc,hl,by omega⟩

theorem Critical.shortWindow (h : Critical F n) (h₂ : 2∉F) :
    ∃ (c : Coloring n), ∃ 𝒯 G C, ShortWindow c F (oddCount F) (matchingBudget F-2)
      (soleExtra F) 𝒯 G C := by
  obtain ⟨c,hc⟩ := h.noPairCase h₂
  have := hc.params
  obtain ⟨𝒯,G,hi,hf⟩ := tightChoice c (by omega)
  obtain ⟨C,hl⟩ := hc.hasCycleInternal hi hf
  exact ⟨c,𝒯,G,C,hc.window hi hf hl⟩

end
end MixedForest
