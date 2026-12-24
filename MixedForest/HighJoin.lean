import MixedForest.HighLarge

/-! # A common one-color price for two distinct components -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {B C : VSet n} {p : Nat} {e : Edge n}

theorem degreeBanIn (hr : rainbow c G) (x : Fin n) (S : VSet n) (L : List Nat) :
    degreeIn G S x ≤ degreeIn (EvenForest.discard c G L) S x + L.length := by
  have hi : rainbow c (induced G S) := rainbowSub hr (fun _ h => h.1)
  have he : EvenForest.discard c (induced G S) L = induced (EvenForest.discard c G L) S := by
    funext e;apply propext;unfold EvenForest.discard induced;grind
  have h := degreeBan hi x L
  rw [he] at h
  exact h

theorem jointBan (hr : rep c G) (hap : apart B C) {i : Nat}
    (hsub : subgraph (EvenForest.discard c G [i]) R) :
    ∃ a b, a+b ≤ 1 ∧ (∀ x, degreeIn G B x ≤ degreeIn R B x+a) ∧
      (∀ y, degreeIn G C y ≤ degreeIn R C y+b) := by
  have h1 (V : VSet n) (x : Fin n) : degreeIn G V x ≤ degreeIn R V x + 1 :=
    Nat.le_trans (degreeBanIn hr.1 x V [i])
      (Nat.add_le_add_right (degreeMono (fun _ h => h) (fun e h _ => hsub e h) x) _)
  by_cases hl : ∃ e, G e ∧ endsIn B e ∧ c e=i
  · obtain ⟨e,he,heB,hc⟩ := hl
    refine ⟨1,0,by decide,h1 B,fun x => degreeMono (S:=C) (fun _ h => h) ?_ x⟩
    intro f hf hfC
    refine hsub f ⟨hf,?_⟩
    intro hh
    have heq := repInject hr.1 hf he ((List.mem_singleton.mp hh).trans hc.symm)
    subst f
    exact hap _ heB.1 hfC.1
  exact ⟨0,1,by decide,fun x => degreeMono (S:=B) (fun _ h => h)
    (fun e he heB => hsub e ⟨he,fun hh => hl ⟨e,he,heB,List.mem_singleton.mp hh⟩⟩) x,h1 C⟩

theorem High.pinnedSide (h : High G N d S T) (hd : 7 ≤ d)
    (hc : component G S B) (hx : B x)
    (ha : a ≤ 1) (hl : ∀ v, degreeIn G B v ≤ degreeIn R B v+a) :
    ∃ P, pathOn R B P ∧ P.head? = some x ∧ d+1 ≤ P.length+a := by
  obtain ⟨y,l,hp,hm⟩ := getPinned R hx
  obtain ⟨z,hz,hz'⟩ := hp.escapeStrict hm (T:=T) (by
    intro v hv ht
    have := ((h.inComponent hc hv (by omega)).2.1 ht).2
    have := hl v;omega)
  have he := (h.inComponent hc hz.mem (by omega)).1 hz'
  have hh := hz.degree hm
  have := hl z
  obtain ⟨P,hP,hhd,_,rfl⟩ := hz
  exact ⟨_,hP,hhd,by omega⟩

theorem High.joinSide (h : High G N d S T) (hd : 7 ≤ d) (hn : N ≤ 2*d+1)
    (hn' : 1 ≤ N) (hr : rep c G)
    (hb : component G S B) (hc : component G S C) (hap : apart B C) :
    ∃ R, rep c R ∧ hasPath R (allV n) N := by
  obtain ⟨x,hx⟩ := hb.2.1.1
  obtain ⟨y,hy⟩ := hc.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  obtain ⟨a,b,hab,hl,hr'⟩ := jointBan hr hap (i:=shade c (x,y)) hsub
  obtain ⟨P,hP,hx',hp⟩ := h.pinnedSide hd hb hx (by omega) hl
  obtain ⟨Q,hQ,hy',hq⟩ := h.pinnedSide hd hc hy (by omega) hr'
  have hh := kpJoin (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
    (pathWiden hQ (fun _ _ => trivial)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hap _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨R,hR,pathLengthDown hh hn' (by simp;omega)⟩


theorem smallPartition (hj : IsMixed J) (h2 : 2 ∉ J)
    (ho : N=J.sum+3) (hd : RestoreData N d q b η) (hu : d ≤ 6) :
    ∃ A B, (3::J).Perm (A++B) ∧ 0 < A.sum ∧ A.sum ≤ d+1 ∧ 0 < B.sum ∧ B.sum ≤ d+1 := by
  obtain ⟨i,j,L,hp,hi,hi',hj',hj''⟩ := mixedPairOrders hj
  have he : j≠2 := fun h => h2 (hp.mem_iff.mpr (by simp [h]))
  have ⟨h1,h2,h3,_,_,_,h5,_⟩ := hd.range
  rw [perm_total hp,List.sum_cons,List.sum_cons] at ho
  by_cases h : j=4 ∧ d=6
  · refine ⟨[3,j],i::L,(hp.cons _).trans ((List.Perm.swap j i L).cons _),?_⟩
    simp only [List.sum_cons,List.sum_nil]
    omega
  refine ⟨[3,i],j::L,hp.cons _,?_⟩
  simp only [List.sum_cons,List.sum_nil]
  omega

theorem High.shortJoin (h : High G N d S T) (hr : rep c G)
    (hd : RestoreData N d q b η) (hu : d ≤ 6)
    (hj : IsMixed J) (h2 : 2 ∉ J) (ho : N=J.sum+3)
    (hb : component G S B) (hc : component G S C) (hap : apart B C) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨A,D,hp,ha,ha',hd',hd''⟩ := smallPartition hj h2 ho hd hu
  obtain ⟨x,y,l,hx,_,_,hl⟩ := h.ordinaryEnd hb hd.range.1
  obtain ⟨z,w,r,hz,_,_,hr'⟩ := h.ordinaryEnd hc hd.range.1
  have hA := Packs.fromLong (hx.copyLen ha (Nat.le_trans ha' hl)) ha (Nat.le_refl _)
  have hB := Packs.fromLong (hz.copyLen hd' (Nat.le_trans hd'' hr')) hd' (Nat.le_refl _)
  exact ((hA.append hB hap).perm hp.symm).rainbowCopy hr

theorem noRestoreTrial (hw : RestoreWindow N d q n D)
    (h : Trial c J N D) (hd : RestoreData N d q b η)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c) (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N)
    (hj : IsMixed J) (h2 : 2 ∉ J) : False := by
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
  have hap := separate hB hC hy' hny
  by_cases hh : d ≤ 6
  · exact h.avoid (hu.shortJoin hG.full hd hh hj h2 h.order hB hC hap)
  obtain ⟨R,hR,hp⟩ := hu.joinSide (by omega) (by omega) (by omega) hG.full hB hC hap
  exact h.noPath hR hp

end
end MixedForest
