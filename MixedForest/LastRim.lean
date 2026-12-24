import MixedForest.Corridor

/-! # The independent exterior at order N minus two -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


namespace NoPairCase

variable (a₀ : NoPairCase c F q b η)
include a₀

theorem hostCap (hK : K₀=2*b+q+2) :
    4*n < 4*K₀ + (2*b+5*q+9) + 4 := by
  obtain ⟨hq,hb,he,hN,hn⟩ := a₀.params
  have hs := crossingSlack hb (by omega : η=1 ∨ 2*q+2≤b)
  have h := a₀.palette.2.2
  have ht := splitExact (n:=n-1) (b:=b) (by omega)
  have hv := twiceChoose (b+1)
  have hu := twiceChoose (2*b+q+2)
  have hw := congrArg (b*·) (show n-1+1=n by omega)
  apply Nat.lt_of_not_ge;intro hh
  have := Nat.mul_le_mul_left b hh
  subst K₀
  grind

/-- Off-cycle price at most one per vertex leaves a Hamiltonian core
after both prescribed colors are banned. -/
theorem heavyRim (hr : rainbow c G) (hk : card S+2=F.sum) :
    countIn G S + (n-card S)<UsesColors c := by
  obtain ⟨hq,hb,he,hN,hn⟩ := a₀.params
  obtain ⟨h₁,h₂,-⟩ := a₀.palette
  have ht := a₀.hostCap (show card S=2*b+q+2 by omega)
  rw [←show card S=2*b+q+2 by omega] at h₁
  apply Nat.lt_of_not_ge
  intro hg
  have hd : chooseTwo (card S)+5≤countIn G S+card S := by
    by_cases h : b=2
    · have := splitExact (b:=2) (n:=n) (by omega)
      rw [h] at h₂
      rw [show chooseTwo (2+1)=3 by decide] at this
      rw [show card S=7 by omega,show chooseTwo 7=21 by decide] at h₁ ⊢
      omega
    omega
  obtain ⟨R,hr',hs⟩ := extendRainbow hr
  have hl : countIn G S≤countIn R S := monoSize (fun _ he => ⟨hs _ he.1,he.2⟩)
  have hlong := denseTwoStep hr' (by omega : 3≤card S) (by omega) h₁ (by omega)
  rw [hk] at hlong
  exact a₀.avoids (rainbowContain (cut_one F) hlong)

theorem singlePart (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hc : cycleOn G (allV n) C) (hl : C.length+2=F.sum) :
    connected G (allV n) ∧ rep c G := by
  have h := noStringOf a₀.mixed a₀.avoids
  have hN : 0<F.sum := by omega
  obtain ⟨S,hs,hsb⟩ := partContains hi (cycleVertexTwoConnected hc).2.1
  have hS : connected G S := hi.2.2.1 S hs
  have hp := dcOpen (show cycleOn G S C from ⟨hc.1,hc.2.1,hsb,hc.2.2.2⟩)
  have hn := h.offPart hN hi hs hf hp.1 (by decide : 2≤2) (by omega)
  have h₁ := cardList hc.2.1
  have h₂ : C.length<card S := by
    have hw := cardMono hsb
    by_cases hk : card S+2=F.sum
    · have := a₀.heavyRim hi.2.1 hk
      omega
    omega
  obtain ⟨x,hx,hout,hr⟩ := meetSet hS hsb (by have := hc.1;omega) (by omega)
  obtain ⟨P,hP,hq⟩ := withinCycleTail (show cycleOn G S C from
    ⟨hc.1,hc.2.1,hsb,hc.2.2.2⟩) hx hr hout
  have := h.internal hN hi hs hP (by omega)
  subst S
  exact ⟨hS,hi.2.1,fun e => hi.2.2.2.2 _ (fun hm => by
    obtain ⟨e',he',-⟩ := (memColors _).mp hm
    exact he' ⟨_,hs,trivial,trivial⟩)⟩

theorem independentAtRim (hr : rep c G) (hg : connected G (allV n))
    (hc : cycleOn G (allV n) C) (hl : C.length+2=F.sum) :
    noCross G (outside (verts C)) (outside (verts C)) ∧
      (∀ x, x∉C → hasRoot G (verts C) x) ∧
      ∃ x, x∉C ∧ 2≤card (into G (verts C) x) := by
  have hh := noStringOf a₀.mixed a₀.avoids
  have hC : 0<card (verts C) := by rw [cardList hc.2.1];have := hc.1;omega
  have h₀ : noCross G (outside (verts C)) (outside (verts C)) := by
    apply Classical.byContradiction
    intro hno
    obtain ⟨x,y,l,hl',hx,hp,-⟩ := rootLongest hg hC hno
    obtain ⟨P,hP,hq⟩ := cycleAppend hc hx hp
    have := hh.short (by omega) hr.1 hP
    omega
  refine ⟨h₀,?_,?_⟩
  · intro x hx
    obtain ⟨A,hA,ha⟩ := componentAt G (S:=outside (verts C)) hx
    obtain ⟨v,hv,hh⟩ := partTouches hg hC hA
    have hs : ∀ z, A z → z=x :=
      propagate hA.2.1 ha (T:=fun z => z=x) rfl
        (fun i j _ hi hj he => (h₀ _ _ (hA.1 _ hi) (hA.1 _ hj) he).elim)
    exact hs v hv ▸ hh
  apply Classical.byContradiction;intro hn
  have h₁ := contactsMax (G:=G) (A:=outside (verts C)) (B:=verts C)
    (fun _ h h' => h h') (k:=1) (fun x hx => Nat.le_of_not_gt (fun hh' => hn ⟨x,hx,hh'⟩))
  have h₂ := contactsAll G (verts C)
  rw [repSize hr,h₀.insideZero] at h₂
  have := cardOutside (verts C)
  have := a₀.heavyRim hr.1 (by rw [cardList hc.2.1];exact hl : card (verts C)+2=F.sum)
  omega
end NoPairCase

end
end MixedForest
