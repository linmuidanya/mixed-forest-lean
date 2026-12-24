import MixedForest.SixArc

/-! # Separating two groups, including equal half sizes -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {A B C : VSet n} {I : List Nat}

theorem openMin (hd : ∀ z, S z → d ≤ degreeIn G S z)
    (hx : S x) (hs : 3≤card S) (hl : card S≤2*d) :
    ∃ P, pathOn G S P ∧ P.head?=some x ∧ P.length=card S := by
  apply pathOrder _ hx (by omega) (Nat.le_refl _)
  apply Classical.byContradiction;intro hn
  obtain ⟨i,A,hc,_,hh,hA,hi⟩ := cycleObstruction hs hn
  obtain ⟨y,hy⟩ := cardPos hh
  have := hi _ hy
  have := hd _ (hA _ hy);omega

theorem seatBoth
    (hx : A x) (hy : B y) (hap : apart A B) (he : adj G x y)
    (hl : ∀ z, A z → d ≤ degreeIn G A z)
    (hr : ∀ z, B z → d ≤ degreeIn G B z) (hd : 2≤d)
    (hu : card A≤2*d) (hv : card B≤2*d) :
    hasPath G (unionV A B) (card A+card B) := by
  obtain ⟨P,hP,hx',hp⟩ := openMin hl hx (by have := degree_lt_card G hx;have := hl _ hx;omega) hu
  obtain ⟨Q,hQ,hy',hq⟩ := openMin hr hy (by have := degree_lt_card G hy;have := hr _ hy;omega) hv
  have hh := kpJoin (S:=unionV A B) (pathWiden (pathReverse hP) (fun _ hv => .inl hv))
    (pathWiden hQ (fun _ hv => .inr hv)) (List.getLast?_reverse.trans hx') hy'
    he (fun _ h1 h2 => hap _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨_,hh,by simp [hp,hq]⟩

theorem apartTwoGroups (hr : rep c G) (hf : F.Perm (I++J))
    (h₁ : 0<I.sum) (h₂ : I.sum≤d+1) (h₃ : 0<J.sum) (h₄ : J.sum≤2*d-1)
    (hn : F.sum≤n) (h0 : 3≤d) (hd : ∀ z, d≤deg G z)
    (hc : ¬connected G (allV n)) : HasRainbowCopy c F := by
  by_cases h : ∃ A, component G (allV n) A ∧ 2*d-1≤card A
  · obtain ⟨A,hA,hs⟩ := h
    obtain ⟨B,hB,hap⟩ := distinctPart hA hc
    exact groupPacking hr hf h₁ h₃ (fun _ hb ha => hap _ ha hb)
      (pathSufficient hB.2.1.1 (ambientPart hd hB))
      (minPath (S:=A) (d:=d-1) hA.2.1 (by omega) (by intro z hz;have := ambientPart hd hA _ hz;omega))
      (by omega) (by omega)
  have hs (A) (ha : component G (allV n) A) : card A≤2*(d-1) := by
    have : ¬2*d-1≤card A := fun hi => h ⟨A,ha,hi⟩;omega
  have := perm_total hf;rw [List.sum_append] at this
  obtain ⟨A,hA,-⟩ := componentProper G (S:=allV n) (by rw [cardAll];omega) hc
  obtain ⟨B,hB,hap⟩ := distinctPart hA hc
  obtain ⟨x,hx⟩ := hA.2.1.1
  obtain ⟨y,hy⟩ := hB.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  have hh (C) (hC : component G (allV n) C) (u) (hu : C u) :
      d-1 ≤ degreeIn R C u := by
    have := afterBanPart hr hd hC (i:=shade c (x,y)) hsub _ hu;omega
  have hp := seatBoth hx hy hap (ha (x,y) (by simp)) (hh _ hA) (hh _ hB)
    (by omega) (hs _ hA) (hs _ hB)
  by_cases hu : n≤card A+card B
  · exact (Packs.fromLong hp (by omega : 0<F.sum) (by omega)).rainbowCopy hR
  obtain ⟨C,hC,ha',hb'⟩ := thirdPart hA hB hap (by rw [cardAll];omega)
  obtain ⟨z,hz⟩ := hC.2.1.1
  have := degree_lt_card G hx;have := ambientPart hd hA _ hx
  have := degree_lt_card G hy;have := ambientPart hd hB _ hy
  have := degree_lt_card G hz;have := ambientPart hd hC _ hz
  obtain ⟨P,hP,_,hl⟩ := openMin (hh _ hC) hz (by omega) (hs _ hC)
  have hap' : apart C (unionV A B) :=
    fun _ hc => Or.rec (fun ha => ha' _ ha hc) (fun hb => hb' _ hb hc)
  exact groupPacking hR hf h₁ h₃ hap' ⟨_,hP,hl⟩ hp (by omega) (by omega)



theorem sharedTwoSides (hc : connected G (allV n))
    (ha : component G (without (allV n) v) A) (hb : component G (without (allV n) v) B)
    (hap : apart A B) (hd : ∀ z, d≤deg G z) (h0 : 3≤d)
    (hu : card A≤2*(d-1)) (hv : card B≤2*(d-1)) :
    hasPath G (plusRoot (unionV A B) v) (card A+card B+1) := by
  obtain ⟨x,hx,he⟩ := partRoot ha hc
  obtain ⟨y,hy,hf⟩ := partRoot hb hc
  obtain ⟨ha₀,ha₁⟩ := cutMinimum ha hd
  obtain ⟨hb₀,hb₁⟩ := cutMinimum hb hd
  obtain ⟨P,hP,hx',hp⟩ := openMin ha₁ hx (by omega) hu
  obtain ⟨Q,hQ,hy',hq⟩ := openMin hb₁ hy (by omega) hv
  have hv : ¬A v := fun hv => (ha.1 _ hv).2 rfl
  have hh := pathPrepend (pathWiden hP (T:=plusRoot A v) (fun _ h => .inr h)) hx' he
    (.inl rfl) (fun ht => hv (hP.2.2.1 _ ht))
  have h₁ : inside (plusRoot A v) (plusRoot (unionV A B) v) := by
    rintro z (hz|hz)
    · exact .inl hz
    exact .inr (.inl hz)
  have h₂ : apart (plusRoot A v) B := by
    rintro z (rfl|hz) ht
    · exact (hb.1 _ ht).2 rfl
    exact hap _ hz ht
  have h := kpJoin (pathWiden (pathReverse hh) h₁)
    (pathWiden hQ (fun _ hv => .inr (.inr hv))) (List.getLast?_reverse.trans rfl) hy' hf
    (fun _ h1 h2 => h₂ _ (hh.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨_,h,by simp [hp,hq];omega⟩

theorem sideWithRoot (hc : connected G (allV n)) (ha : component G (without (allV n) v) A)
    (hd : ∀ z, d≤deg G z) : hasPath G (plusRoot A v) (d+1) := by
  obtain ⟨x,hx,he⟩ := partRoot ha hc
  obtain ⟨y,l,hp,hl⟩ := getPinned G hx
  have := (cutMinimum ha hd).2 _ hp.mem
  have := hp.degree hl
  obtain ⟨P,hP,hu,_,rfl⟩ := hp
  have hh := pathPrepend (pathWiden hP (T:=plusRoot A v) (fun _ h => .inr h)) hu he
    (.inl rfl) (fun ht => (ha.1 _ (hP.2.2.1 _ ht)).2 rfl)
  exact pathLengthDown hh (by omega) (by simp;omega)

theorem allTightSides (hr : rep c G)
    (hA : component G (without (allV n) v) A) (hB : component G (without (allV n) v) B)
    (hC : component G (without (allV n) v) C)
    (hab : apart A B) (hac : apart A C) (hbc : apart B C)
    (hd : ∀ z, d≤deg G z) (h0 : 3≤d) (h₀ : card C=d)
    (hf : F.Perm (I++J)) (hi : I.sum=d+1) (hj : 0<J.sum) (hj' : J.sum≤2*d-1) :
    HasRainbowCopy c F := by
  let U := plusRoot C v
  have hv : ¬C v := fun hv => (hC.1 _ hv).2 rfl
  have hs : card U=d+1 := by rw [←h₀];exact rootedCard hv
  have hg (z) (hz : U z) : d≤degreeIn G U z := by
    rcases hz with he|hz
    · subst z
      have hn : inside C (into G U v) := by
        intro r hr
        have h := hd r
        rw [partDegree hC hr] at h
        have := degree_lt_card G hr
        exact ⟨.inr hr,by by_cases hh : adj G v r;exact hh;simp [hh] at h;omega⟩
      have := cardMono hn;rw [intoEq G (.inl rfl : U v)] at this;omega
    rw [show U=plusRoot C v from rfl,rootDegree hC hz];exact hd _
  have hu : apart A U := by
    rintro z hz (rfl|ht)
    · exact (hA.1 _ hz).2 rfl
    exact hac _ hz ht
  have hw : apart B U := by
    rintro z hz (rfl|ht)
    · exact (hB.1 _ hz).2 rfl
    exact hbc _ hz ht
  obtain ⟨x,hx⟩ := hA.2.1.1
  obtain ⟨y,hy⟩ := hB.2.1.1
  have hne : x≠y := fun h => hab _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  obtain ⟨a,b,hk,hl,hr'⟩ := jointBan hr hab (i:=shade c (x,y)) hsub
  obtain ⟨u,l,hp,hp'⟩ := getPinned R hx
  obtain ⟨w,m,hq,hq'⟩ := getPinned R hy
  have := (cutMinimum hA hd).2 _ hp.mem
  have := (cutMinimum hB hd).2 _ hq.mem
  have := hl u;have := hr' w
  have := hp.degree hp';have := hq.degree hq'
  obtain ⟨P,hP,hx',-,rfl⟩ := hp
  obtain ⟨Q,hQ,hy',-,rfl⟩ := hq
  have hh := kpJoin (S:=unionV A B) (pathWiden (pathReverse hP) (fun _ hv => .inl hv))
    (pathWiden hQ (fun _ hv => .inr hv)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hab _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  obtain ⟨i,j,hij,_,hz⟩ := jointBan hr hu (i:=shade c (x,y)) hsub
  obtain ⟨L,hL,_,he⟩ := openMin (G:=R) (d:=d-1) (by
    intro z hz';have := hg _ hz';have := hz z;omega) (show U v from .inl rfl) (by omega) (by omega)
  have hap : apart U (unionV A B) := fun z h => Or.rec (fun h' => hu _ h' h) (fun h' => hw _ h' h)
  exact groupPacking hR hf (by omega) (by omega) hap ⟨_,hL,he⟩ ⟨_,hh,rfl⟩
    (by omega) (by rw [List.length_append,List.length_reverse];omega)

end
end MixedForest
