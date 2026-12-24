import MixedForest.FirstBudget

/-! # Choosing roots before the joining color is banned -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {B C : VSet n}

theorem preferredEnd (ha : ∃ v, B v) :
    ∃ x, B x ∧ (∀ a, B a → T a → T x) := by
  by_cases he : ∃ x, B x ∧ T x
  · obtain ⟨x,hx,ht⟩ := he
    exact ⟨_,hx,fun _ _ _ => ht⟩
  obtain ⟨x,hx⟩ := ha
  exact ⟨_,hx,fun _ hu ht => (he ⟨_,hu,ht⟩).elim⟩

theorem High.pinnedPreferred (h : High G N d S T) (hd : 6 ≤ d)
    (hc : component G S B) (hx : B x)
    (hchoice : ∀ v, B v → T v → T x)
    (ha : a ≤ 1) (hl : ∀ v, degreeIn G B v ≤ degreeIn R B v+a) :
    ∃ P, pathOn R B P ∧ P.head? = some x ∧ d+1 ≤ P.length+a := by
  obtain ⟨y,l,hp,hm⟩ := getPinned R hx
  have ht (v) (hv : B v) (ht : T v) : card T ≤ degreeIn R B v := by
    have := ((h.inComponent hc hv (by omega)).2.1 ht).2
    have := hl v;omega
  have he : ∃ z, pathTerm R B x l z ∧ ¬T z := by
    by_cases hy : T y
    · have := removeOneCard hy
      have := ht y hp.mem hy
      have := hp.degree hm
      exact hp.escape hm ht (.inl ⟨hchoice y hp.mem hy,by omega⟩)
    exact ⟨_,hp,hy⟩
  obtain ⟨z,hz,hz'⟩ := he
  have h' := (h.inComponent hc hz.mem (by omega)).1 hz'
  have hh := hz.degree hm
  have := hl z
  obtain ⟨P,hP,hhd,_,rfl⟩ := hz
  exact ⟨_,hP,hhd,by omega⟩

theorem High.joinPreferred (h : High G N d S T) (hd : 6 ≤ d) (hn : N ≤ 2*d+1)
    (hn' : 1 ≤ N) (hr : rep c G)
    (hb : component G S B) (hc : component G S C) (hap : apart B C) :
    ∃ R, rep c R ∧ hasPath R (allV n) N := by
  obtain ⟨x,hx,hpx⟩ := preferredEnd (T:=T) hb.2.1.1
  obtain ⟨y,hy,hpy⟩ := preferredEnd (T:=T) hc.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  obtain ⟨a,b,hab,hl,hr'⟩ := jointBan hr hap (i:=shade c (x,y)) hsub
  obtain ⟨P,hP,hx',hp⟩ := h.pinnedPreferred hd hb hx hpx (by omega) hl
  obtain ⟨Q,hQ,hy',hq⟩ := h.pinnedPreferred hd hc hy hpy (by omega) hr'
  have hh := kpJoin (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
    (pathWiden hQ (fun _ _ => trivial)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hap _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨R,hR,pathLengthDown hh hn' (by simp;omega)⟩



theorem coreNoTriple (hw : RestoreWindow N d q n D)
    (h : Trial c J N D) (hd : RestoreData N d q b η) (hbig : 6≤d)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c) (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N) :
    False := by
  obtain ⟨G,hG⟩ := selectBalanced c (d-1)
  obtain ⟨_,_,hh⟩ := chooseUpper hw h hG.toBalanced hd hk hn
  obtain ⟨S,T,hu⟩ := hh.keep
  have hm := hu.large hG.full h hk hd
  have hd' := hd.range
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨B,hB,_⟩ := componentAt G hx
  have hl := hu.componentBound hB hd (h.noPath hG.full)
  obtain ⟨y,hy,hny⟩ := cardPos (S:=diffV S B) (by have := cardSubtract hB.1;omega)
  obtain ⟨C,hC,hy'⟩ := componentAt G hy
  obtain ⟨R,hR,hp⟩ := hu.joinPreferred hbig (by omega) (by omega) hG.full hB hC
    (separate hB hC hy' hny)
  exact h.noPath hR hp

end
end MixedForest
