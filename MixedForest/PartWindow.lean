import MixedForest.BadCase

/-! # A tight internal representative and the nonmain edge allowance -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


/-- For a connected representative the one-part partition suffices.
The disconnected case is the tight partition from EvenForest.Bounds. -/
theorem tightChoice (c : Coloring n) (hn : 2≤n) :
    ∃ 𝒯 G, internalRep c 𝒯 G ∧ crossCount c 𝒯+1 ≤ 𝒯.length := by
  by_cases h : connectedRep c
  · obtain ⟨G,hr,hg⟩ := h
    have no : ∀ e, ¬crossing [allV n] e :=
      fun e he => he ⟨allV n,by simp,trivial,trivial⟩
    have hx : colors c (crossing [allV n])=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨e,he,-⟩ := (memColors _).mp hi
      exact no _ he
    refine ⟨[allV n],G,⟨?_,hr.1,?_,fun e _ => ⟨no _,by simp [hx]⟩,
      fun e _ => hr.2 e⟩,by simp [crossCount,hx]⟩
    · refine ⟨by simp,?_,fun _ => ⟨allV n,by simp,trivial⟩,?_⟩
      · intro U hu
        rw [List.mem_singleton.mp hu]
        exact ⟨⟨0,by omega⟩,trivial⟩
      intro S hs T ht hst
      exact (hst ((List.mem_singleton.mp hs).trans (List.mem_singleton.mp ht).symm)).elim
    intro S hs
    rwa [List.mem_singleton.mp hs]
  obtain ⟨𝒯,G,hi,-,hh,-⟩ := badPartition hn h
  exact ⟨_,_,hi,by omega⟩

theorem partSealed (hi : internalRep c 𝒯 G) (hs : S∈𝒯) (hx : S x)
    (ha : adj G x y) : S y := by
  obtain ⟨e,he,hg⟩ := ha
  obtain ⟨B,hb,h1,h2⟩ := Classical.byContradiction
    (fun h => (hi.2.2.2.1 e hg).1 h) (p:=∃ B∈𝒯, endsIn B e)
  have hxy : B x ∧ B y := by have := pairVertices he;grind
  by_cases hh : S=B
  · exact hh.symm ▸ hxy.2
  exact (hi.1.2.2.2 _ hs _ hb hh x hx hxy.1).elim

theorem partContains (hi : internalRep c 𝒯 G) (ht : connected G T) :
    ∃ S∈𝒯, inside T S := by
  obtain ⟨x,hx⟩ := ht.1
  obtain ⟨S,hs,hxs⟩ := hi.1.2.2.1 x
  exact ⟨S,hs,propagate ht hx hxs (fun _ _ h _ _ ha => partSealed hi hs h ha)⟩

def NoString (c : Coloring n) (N : Nat) : Prop :=
  ∀ G, rep c G → ¬hasPath G (allV n) N

theorem noStringOf (hf : IsMixed F) (hno : ¬HasRainbowCopy c F) :
    NoString c F.sum := by
  intro G hr hp
  exact hno ((Packs.fromLong hp (by have := hf.sizes; omega : 0 < F.sum) (Nat.le_refl _)).rainbowCopy hr)

theorem NoString.short (h : NoString c N) (hN : 0<N) (hr : rainbow c G)
    (hp : pathOn G S P) : P.length<N := by
  obtain ⟨R,hR,hsub⟩ := extendRainbow hr
  exact Nat.lt_of_not_ge (fun hh => h R hR
    (pathLengthDown (pathWiden (pathLift hp hsub) (fun _ _ => trivial)) hN hh))

theorem NoString.sum (h : NoString c N) (hN : 0<N) (hi : internalRep c 𝒯 G)
    (hs : S∈𝒯) (ht : T∈𝒯) (he : S≠T) (hp : pathOn G S P)
    (hq : pathOn G T Q) : P.length+Q.length<N := by
  obtain ⟨R,hr,-,hl⟩ := freshJoin hi hs ht he hp hq
  have := h.short hN hr.1 hl
  rwa [List.length_append] at this

theorem NoString.offPart (h : NoString c N) (hN : 0<N) (hi : internalRep c 𝒯 G)
    (hs : S∈𝒯) (hf : crossCount c 𝒯+1≤𝒯.length) (hp : pathOn G S P)
    (hd : 2≤d) (he : N≤P.length+d+1) :
    2*UsesColors c≤2*countIn G S+d*(n-card S) := by
  apply partsLeft hi hs hf
  intro T ht he'
  exact pathPartEG hd (hi.2.2.1 T ht) (fun Q hq => by
    have := h.sum hN hi hs ht (Ne.symm he') hp hq
    omega)


theorem NoString.internal (h : NoString c N) (hN : 0<N) (hi : internalRep c 𝒯 G)
    (hs : S∈𝒯) (hp : pathOn G S P) (hl : N≤P.length+1) : S=allV n := by
  have hall : inside (allV n) S := by
    intro i _
    obtain ⟨T,hT,hti⟩ := hi.1.2.2.1 i
    by_cases ht : S=T
    · exact ht.symm ▸ hti
    have := h.sum hN hi hs hT ht hp (pathSingleton G hti)
    simp at this
    omega
  exact funext fun i => propext ⟨fun _ => trivial,hall i⟩

theorem NoString.room (h : NoString c N) (hN : 0<N) (hn : N≤n) (hi : internalRep c 𝒯 G)
    (hc : cycleOn G (allV n) C) : C.length+2≤N := by
  obtain ⟨S,hs,hsub⟩ := partContains hi (cycleVertexTwoConnected hc).2.1
  by_cases hl : N≤C.length+1
  · have he := h.internal hN hi hs
      (dcOpen (show cycleOn G S C from ⟨hc.1,hc.2.1,hsub,hc.2.2.2⟩)).1 hl
    subst S
    exact connectedCycleRoom (hi.2.2.1 _ hs) hc hn hN
      (by rintro ⟨Q,hq,hl⟩;have := h.short hN hi.2.1 hq;omega)
  omega

theorem cycleCost (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hn : 0<n) (hb : 2*(n-1)<UsesColors c) :
    ∃ C, longestCycle G (allV n) C ∧ 2<C.length := by
  have := internalCount hi
  have := partitionSize hi.1 hn
  exact cycleMax (Nat.le_refl 2) (by rw [cardAll];omega)
    (by rw [cardAll,countAllEdges];omega)

end
end MixedForest
