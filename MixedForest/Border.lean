import MixedForest.PairBridge

/-! # High components joined with shared or private exterior neighbors -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d l : Nat} {C : VSet n}

/-- A degree condition which allows distinct arms to reach a common exterior vertex. -/
structure Border (G : Graph n) (d : Nat) (S B : VSet n) : Prop where
  small : card B ≤ 1
  total : ∀ u, S u → d ≤ deg G u
  mild : ∀ u, S u → ¬B u → d ≤ degreeIn G S u + 1
  floor : ∀ u, S u → d ≤ degreeIn G S u + 2

theorem Border.reach (h : Border G d S B) (hd : 4≤d)
    (hc : component G S A) (hx : A x) :
    ∃ P, pathOn G A P ∧ P.head?=some x ∧ d≤P.length := by
  obtain ⟨y,l,hy,hm⟩ := getPinned G hx
  obtain ⟨z,hz,hB⟩ := hy.escapeStrict (T:=B) hm (by
    intro a ha _;rw [componentDegree hc ha]
    have := h.floor _ (hc.1 _ ha);have := h.small;omega)
  have he := hz.degree hm
  have hb := hz.mem
  rw [componentDegree hc hb] at he
  have := h.mild _ (hc.1 _ hb) hB
  obtain ⟨P,hP,he',_,rfl⟩ := hz
  exact ⟨P,hP,he',by omega⟩

theorem Border.shared (h : Border G d S B) (hd : 4 ≤ d)
    (hb : component G S A) (hc : component G S C) (hap : apart A C)
    (hx : A x) (hy : C y) (hz : ¬S z) (ha : adj G x z) (hb' : adj G y z) :
    hasPath G (allV n) (2*d+1) := by
  obtain ⟨P,hP,hx',hp⟩ := h.reach hd hb hx
  obtain ⟨Q,hQ,hy',hq⟩ := h.reach hd hc hy
  have hz' : z ∉ P.reverse := fun h => hz (hb.1 _ (hP.2.2.1 z (List.mem_reverse.mp h)))
  have ht := pathSnoc (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
    (List.getLast?_reverse.trans hx') ha trivial hz'
  have hh := kpJoin ht (pathWiden hQ (fun _ _ => trivial)) (by simp) hy' (adjSym hb') (by
    intro v hv hv'
    rcases List.mem_append.mp hv with hv|hv
    · exact hap _ (hP.2.2.1 v (List.mem_reverse.mp hv)) (hQ.2.2.1 v hv')
    have := List.mem_singleton.mp hv;subst v
    exact hz (hc.1 _ (hQ.2.2.1 z hv')))
  exact pathLengthDown hh (by omega) (by simp;omega)

theorem Border.arm (h : Border G d S B) (hd : 4 ≤ d)
    (hc : component G S A) (hx : A x)
    (hchoice : ∀ v, A v → B v → B x)
    (ha : l ≤ 1) (hl : ∀ U, inside U (armSet G S S B A) → ∀ v, degreeIn G U v ≤ degreeIn R U v+l) :
    ∃ P, pathOn R (armSet G S S B A) P ∧ P.head? = some x ∧ d+1 ≤ P.length+l := by
  let V := armSet G S S B A
  have hi : inside A V := fun _ h => .inl h
  obtain ⟨y,k,hp,hm⟩ := getPinned R hx
  have hh := hp.degree hm
  have hy := hp.mem
  have hy' := hc.1 _ hy
  have he := hl A hi y
  rw [componentDegree hc hy] at he
  have hne : x≠y := hp.ne (by have := h.floor _ hy';omega)
  have hb : ¬B y := fun hb => hne (equalSingle (hchoice y hy hb) hb h.small)
  have := h.mild y hy' hb
  obtain ⟨P,hP,hhd,hend,rfl⟩ := hp
  by_cases hℓ : d+1≤P.length+l
  · exact ⟨P,pathWiden hP hi,hhd,hℓ⟩
  have ht : S y := hy'
  have hv : d ≤ degreeIn G V y := by
    apply Nat.le_trans (h.total _ hy')
    apply cardMono
    intro z hz
    apply indAdj.mpr
    refine ⟨hz,hi _ hy,?_⟩
    by_cases h' : S z
    · exact .inl (hc.2.2 y z hy h' hz)
    exact .inr ⟨h',y,hy,ht,hb,hz⟩
  have hg := hl V (fun _ h => h) y
  have ht' : inside (neighbors (induced R A) y) (neighbors (induced R V) y) := by
    intro z hz
    exact indAdj.mpr ⟨(indAdj.mp hz).1,hi _ hy,hi _ (indAdj.mp hz).2.2⟩
  have hs := cardSubtract ht'
  change degreeIn R A y + _ = degreeIn R V y at hs
  obtain ⟨z,hz,hn⟩ := cardPos (S:=diffV (neighbors (induced R V) y) (neighbors (induced R A) y)) (by omega)
  have hq := indAdj.mp hz
  refine ⟨P++[z],pathSnoc (pathWiden hP hi) hend hq.1 hq.2.2 ?_,by simp [hhd],by simp;omega⟩
  exact fun h => hn (indAdj.mpr ⟨hq.1,hy,hP.2.2.1 z h⟩)

theorem Border.join (h : Border G d S B) (hd : 4 ≤ d) (hr : rep c G)
    (hb : component G S A) (hc : component G S C) (hap : apart A C) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
  obtain ⟨x,hx,hpx⟩ := preferredEnd (T:=B) hb.2.1.1
  obtain ⟨y,hy,hpy⟩ := preferredEnd (T:=B) hc.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  by_cases hs : apart (armSet G S S B A) (armSet G S S B C)
  case neg =>
    unfold apart at hs;simp only [Classical.not_forall,not_not] at hs
    obtain ⟨z,hz,hz'⟩ := hs
    rcases hz with ha|⟨hnz,p,hp,_,_,hpa⟩
    · rcases hz' with hb'|hb'
      · exact (hap _ ha hb').elim
      exact (hb'.1 (hb.1 _ ha)).elim
    rcases hz' with hx|⟨_,q,hq,_,_,hqb⟩
    · exact (hnz (hc.1 _ hx)).elim
    exact ⟨G,hr,h.shared hd hb hc hap hp hq hnz hpa hqb⟩
  obtain ⟨a,b,hab,hl,hr'⟩ := jointBanFlex hr hs (i:=shade c (x,y)) hsub
  obtain ⟨P,hP,hx',hp⟩ := h.arm hd hb hx hpx (by omega) hl
  obtain ⟨Q,hQ,hy',hq⟩ := h.arm hd hc hy hpy (by omega) hr'
  have hh := kpJoin (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
    (pathWiden hQ (fun _ _ => trivial)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hs _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨R,hR,pathLengthDown hh (by omega) (by simp;omega)⟩




/-- An arm beginning at the lost bridge endpoint can reach an exterior neighbor
at its other end, since that end cannot use the bridge. -/
theorem Border.bridgeArm (h : Border G d S B) (hd : 6≤d) (hr : rainbow c G)
    (hc : component (EvenForest.discard c G [i]) S A) (hx : A x)
    (hy : S y) (hn : ¬A y) (ha : adj G x y) :
    (∃ P, pathOn G A P ∧ P.head?=some x ∧ d≤P.length) ∧
    (∃ P, pathOn G (fun x => A x ∨ ¬ S x) P ∧ P.head?=some x ∧ d+1≤P.length) := by
  let V := fun x => A x ∨ ¬ S x
  have hi : inside A V := fun _ h => .inl h
  have hf (v) (hv : A v) : d ≤ degreeIn G A v+3 := by
    have he := h.floor _ (hc.1 _ hv)
    have hj := degreeBanIn hr v S [i]
    have hk := degreeMono (G:=EvenForest.discard c G [i]) (H:=G) (S:=A) (T:=A)
      (fun _ h => h) (fun _ h _ => h.1) v
    rw [componentDegree hc hv] at hk
    simp only [List.length_singleton] at hj
    omega
  obtain ⟨a,l,hp,hm⟩ := getPinned G hx
  obtain ⟨z,hz,hb⟩ := hp.escapeStrict (T:=B) hm (by
    intro u hu _;have := hf u hu;have := h.small;omega)
  have he := hz.degree hm
  have hv := hz.mem
  have hne := hz.ne (by have := hf _ hv;omega)
  have kept (v) (hv' : S v) (hh : adj G z v) : A v := by
    obtain ⟨e,he,heg⟩ := ha
    have hei : c e=i := Classical.byContradiction fun he' =>
      hn (hc.2.2 x y hx hy ⟨e,he,heg,by simpa using he'⟩)
    obtain ⟨f,hf,hfg⟩ := hh
    apply hc.2.2 z v hv hv'
    refine ⟨f,hf,hfg,?_⟩
    intro hh
    have hev := repInject hr heg hfg (hei.trans (List.mem_singleton.mp hh).symm)
    subst f
    exact ((pairEnds he).2.2 z (pairEnds hf).1).elim (Ne.symm hne) (fun h => hn (h ▸ hv))
  have hd1 := h.mild _ (hc.1 _ hv) hb
  have hd2 : degreeIn G S z ≤ degreeIn G A z := by
    apply cardMono;intro v hv'
    obtain ⟨ha,_,hsv⟩ := indAdj.mp hv'
    exact indAdj.mpr ⟨ha,hv,kept _ hsv ha⟩
  have hd3 : d ≤ degreeIn G V z := by
    apply Nat.le_trans (h.total _ (hc.1 _ hv))
    apply cardMono;intro v hv'
    exact indAdj.mpr ⟨hv',hi _ hv,or_iff_not_imp_right.mpr (fun h => kept _ (not_not.mp h) hv')⟩
  obtain ⟨P,hP,hhd,hend,rfl⟩ := hz
  refine ⟨⟨P,hP,hhd,by omega⟩,?_⟩
  by_cases hq : d+1≤P.length
  · exact ⟨P,pathWiden hP hi,hhd,hq⟩
  have ht' : inside (neighbors (induced G A) z) (neighbors (induced G V) z) := by
    intro v hz
    exact indAdj.mpr ⟨(indAdj.mp hz).1,hi _ hv,hi _ (indAdj.mp hz).2.2⟩
  have hs := cardSubtract ht'
  change degreeIn G A z + _ = degreeIn G V z at hs
  obtain ⟨v,hz,hn⟩ := cardPos (S:=diffV (neighbors (induced G V) z) (neighbors (induced G A) z)) (by omega)
  have hq := indAdj.mp hz
  refine ⟨P++[v],pathSnoc (pathWiden hP hi) hend hq.1 hq.2.2 ?_,by simp [hhd],by simp;omega⟩
  exact fun h => hn (indAdj.mpr ⟨hq.1,hv,hP.2.2.1 v h⟩)


theorem Border.cut (h : Border G d S B) (hd : 6≤d) (hr : rep c G)
    (hc : component (EvenForest.discard c G [i]) S A) (ha : 0<card (diffV S A)) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
  by_cases hcross : ∃ x y, A x ∧ S y ∧ ¬A y ∧ adj G x y
  · obtain ⟨x,y,hx,hy,hn,hxy⟩ := hcross
    obtain ⟨C,hC,hy'⟩ := componentAt (EvenForest.discard c G [i]) hy
    have hs := EvenForest.CycleBound.separate hc hC hy' hn
    obtain ⟨P,hP,hp,hl⟩ := (h.bridgeArm hd hr.1 hc hx hy hn hxy).2
    obtain ⟨Q,hQ,hq,hm⟩ := (h.bridgeArm hd hr.1 hC hy' (hc.1 _ hx) (hs x hx) (adjSym hxy)).1
    have hh := kpJoin (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
      (pathWiden hQ (fun _ _ => trivial)) (List.getLast?_reverse.trans hp) hq hxy (by
        intro v hv hv'
        have hc := hQ.2.2.1 v hv'
        exact (hP.2.2.1 _ (List.mem_reverse.mp hv)).elim (fun h => hs _ h hc) (fun h => h (hC.1 _ hc)))
    exact ⟨G,hr,pathLengthDown hh (by omega) (by simp;omega)⟩
  have hc' : component G S A :=
    ⟨hc.1,⟨hc.2.1.1,fun x y hx hy => by
      obtain ⟨P,hP,hx',hy'⟩ := hc.2.1.2 x y hx hy
      exact ⟨P,pathLift hP (fun _ h => h.1),hx',hy'⟩⟩,
     fun x y hx hy hh => by
      apply Classical.byContradiction;intro hn;exact hcross ⟨x,y,hx,hy,hn,hh⟩⟩
  obtain ⟨y,hy,hn⟩ := cardPos ha
  obtain ⟨C,hC,hy'⟩ := componentAt G hy
  exact h.join (by omega) hr hc' hC (EvenForest.CycleBound.separate hc' hC hy' hn)

theorem lossOneSet (hr : rainbow c G) (hi : inside A S)
    (hg : ∀ x, A x → d ≤ degreeIn G S x)
    (he : ∀ x, A x → degreeIn (EvenForest.discard c G [i]) S x ≤ l) :
    (d-l)*card A ≤ 2 := by
  have hG := minCharge hi hg
  have hR := lowCharge hi he
  have hmono := monoCount (H:=G) (G:=EvenForest.discard c G [i]) (fun _ h => h.1) (diffV S A)
  have hS := discardLoss hr S [i]
  have hB := discardLoss hr A [i]
  rw [List.length_singleton] at hS hB
  rw [Nat.sub_mul];omega

theorem Border.longEnd (h : Border G d S B) (hd : 7≤d) (hr : rainbow c G)
    (ht : card T≤3) (hreg : ∀ v, S v → ¬T v → d≤degreeIn G S v)
    (hp : pathTerm (EvenForest.discard c G [i]) S x l y)
    (hm : pinned (EvenForest.discard c G [i]) S x l) :
    ∃ z, pathTerm (EvenForest.discard c G [i]) S x l z ∧
      d≤degreeIn (EvenForest.discard c G [i]) S z := by
  apply Classical.byContradiction;intro hno
  let E := pathTerm (EvenForest.discard c G [i]) S x l
  have hi : inside E S := fun _ h => h.mem
  have he (v) (hv : E v) :
      degreeIn (EvenForest.discard c G [i]) S v ≤ d-1 := by
    have : ¬d≤degreeIn (EvenForest.discard c G [i]) S v := fun h => hno ⟨v,hv,h⟩
    omega
  have hh := h.floor _ hp.mem
  have h₁ := degreeBanIn hr y S [i]
  rw [List.length_singleton] at h₁
  have h₂ := hp.count hm
  change _ ≤ card E at h₂
  have ha : inside (diffV E B) S := fun _ h => hi _ h.1
  have h₃ := lossOneSet hr ha (d:=d-1) (l:=card E) (i:=i) (fun v hv => by
    have := h.mild v (ha _ hv) hv.2;omega) (fun _ hv => pathTerm.count hv.1 hm)
  have h₄ := cardAfter E B
  have := h.small
  have h₆ : 6≤card E := by
    by_cases h' : 0 < d-1-card E
    · have := Nat.le_mul_of_pos_left (card (diffV E B)) h';omega
    omega
  have hb : inside (diffV E T) S := fun _ h => hi _ h.1
  have h₇ := lossOneSet hr hb (fun v hv => hreg v (hb _ hv) hv.2) (fun _ hv => he _ hv.1)
  rw [show d-(d-1)=1 by omega,Nat.one_mul] at h₇
  have := cardAfter E T;omega


theorem Border.insidePath (h : Border G d S B) (hd : 7≤d) (hr : rainbow c G)
    (ht : card T≤3) (hreg : ∀ v, S v → ¬T v → d≤degreeIn G S v)
    (hc : connected (EvenForest.discard c G [i]) S)
    (hk : 0<k) (hs : k≤card S) (hk' : k≤2*d+1) :
    hasPath (EvenForest.discard c G [i]) S k := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨x,y,l,ha,hm⟩ := longestEnds (EvenForest.discard c G [i]) hx
  obtain ⟨z,hz,hz'⟩ := h.longEnd hd hr ht hreg ha (hm.fixed _)
  obtain ⟨v,hv,hv'⟩ := h.longEnd hd hr ht hreg hz.flip (hm.fixed _)
  apply hv.copyLen hk
  apply Nat.le_of_not_gt;intro hlow
  have := sumOrSpans hc hv hm (by omega)
  omega

theorem componentProper (G : Graph n) (hs : 0<card S)
    (hn : ¬connected G S) : ∃ A, component G S A ∧ 0<card (diffV S A) := by
  obtain ⟨x,hx⟩ := cardPos hs
  obtain ⟨A,hA,ha⟩ := componentAt G hx
  refine ⟨A,hA,?_⟩
  apply Classical.byContradiction;intro hnone
  apply hn
  have he : S=A := by
    funext y;apply propext
    exact ⟨fun hy => Classical.byContradiction fun hn =>
      hnone (by have := removeOneCard (X:=diffV S A) (x:=y) ⟨hy,hn⟩;omega), hA.1 _⟩
  rw [he];exact hA.2.1

theorem Border.finish (h : Border G d S B) (hd : 8≤d) (hr : rep c G)
    (h2 : 2∈F) (hN : 2*d ≤ F.sum) (hN' : F.sum ≤ 2*d+1)
    (hn : F.sum < n) (hs : F.sum ≤ card S+2) : HasRainbowCopy c F := by
  by_cases hfull : F.sum ≤ card S
  · by_cases hc : connected G S
    · have he (v) (hv : S v) (_ : B v) : card B<degreeIn G S v := by
        have := h.floor _ hv;have := h.small;omega
      by_cases hodd : F.sum=2*d+1
      · have hp := longComponentOdd hc (by omega : 2*d+1≤card S) he
          (fun v hv hb => ⟨h.mild _ hv hb,h.total _ hv⟩)
        exact (Packs.fromLong hp (by omega) (by omega : F.sum≤2*d+1)).rainbowCopy hr
      have hp := longComponent (d:=d-1) (by omega) hc hfull (by omega) he (by
        intro v hv hb;have := h.mild v hv hb;have := h.total _ hv;omega)
      exact (Packs.fromLong hp (by omega) (Nat.le_refl _)).rainbowCopy hr
    obtain ⟨A,hA,he⟩ := componentProper G (by omega) hc
    obtain ⟨y,hy,hn⟩ := cardPos he
    obtain ⟨C,hC,hy'⟩ := componentAt G hy
    obtain ⟨R,hR,hp⟩ := h.join (by omega) hr hA hC (EvenForest.CycleBound.separate hA hC hy' hn)
    exact (Packs.fromLong hp (by omega) hN').rainbowCopy hR
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  by_cases hc : connected (EvenForest.discard c G [shade c (u,v)]) S
  · have h' : Border G (d-1) S B :=
      ⟨h.small,fun x hx => by have := h.total x hx;omega,
       fun x hx hb => by have := h.mild x hx hb;omega,
       fun x hx => by have := h.floor x hx;omega⟩
    have hp := h'.insidePath (k:=F.sum-2) (T:=B) (by omega) hr.1 (by have := h.small;omega)
      (fun x hx hb => by have := h.mild x hx hb;omega) hc (by omega) (by omega) (by omega)
    obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
    have hi : inside S (free u v) := by intro v hv';unfold free;unfold outside at hu hv;grind
    obtain ⟨P,hp,he⟩ := hp
    exact pathAndPair hR (hA (u,v) (by simp)) h2 ⟨P,pathWiden (pathLift hp hB) hi,he⟩ (by omega)
  obtain ⟨A,hA,he⟩ := componentProper _ (by omega) hc
  obtain ⟨R,hR,hp⟩ := h.cut (by omega) hr hA he
  exact (Packs.fromLong hp (by omega) hN').rainbowCopy hR


end
end MixedForest
