import MixedForest.MatchedPrice

/-! # Opening a four-vertex path in the optimized residual -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem leafFour (hm : card S=5) (hn : ¬hasPath R S 5)
    (hp : pathOn R S [a,b,p,q]) (hx : S x) (hx' : x ∉ [a,b,p,q]) :
    (adj R x b ∨ adj R x p ∨ degreeIn R S x=0) ∧ degreeIn R S x ≤ 1 := by
  have hl : ∀ y, S y → adj R x y → y = b ∨ y = p := by
    intro y hy he
    have hset : S = verts [x,a,b,p,q] := by
      have hd := List.nodup_cons.mpr ⟨hx',hp.2.1⟩
      symm
      apply eqOfCard
      · intro z hz
        exact (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hx) (hp.2.2.1 _)
      rw [cardList hd,hm];exact Nat.le_refl _
    have h : y ∈ [x,a,b,p,q] := by rw [hset] at hy;exact hy
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (adjNe he rfl).elim
    · exact (hn ⟨_,pathPrepend hp rfl he hx hx',rfl⟩).elim
    · exact .inl rfl
    · exact .inr rfl
    exact (hn ⟨_,pathSnoc hp rfl (adjSym he) hx hx',rfl⟩).elim
  have hn' : ¬(adj R x b ∧ adj R x p) := by
    rintro ⟨ha,hb⟩
    have h1 := indexAdj (i:=0) (x:=a) (y:=b) hp.2.2.2 hp.2.1 rfl rfl
    have h2 := indexAdj (i:=2) (x:=p) (y:=q) hp.2.2.2 hp.2.1 rfl rfl
    have ht := hp.2.1
    simp at ht hx'
    have h3 := path4 (hp.2.2.1 b (by simp [verts])) hx (hp.2.2.1 p (by simp [verts]))
      (hp.2.2.1 q (by simp [verts])) (adjSym ha) hb h2 (by grind) (by grind) (by grind)
    exact hn ⟨_,pathPrepend h3 rfl h1 (hp.2.2.1 a (by simp [verts])) (by simp;grind),rfl⟩
  by_cases hb : adj R x b
  · refine ⟨.inl hb,?_⟩
    apply lenSubset (r:=[b]) (distinctVertices _)
    intro y hy
    obtain ⟨he,_,hy'⟩ := indAdj.mp (vertexMem.mp hy)
    rw [List.mem_singleton]
    exact (hl _ hy' he).resolve_right (fun h => hn' ⟨hb,h ▸ he⟩)
  by_cases hp' : adj R x p
  · refine ⟨.inr (.inl hp'),?_⟩
    apply lenSubset (r:=[p]) (distinctVertices _)
    intro y hy
    obtain ⟨he,_,hy'⟩ := indAdj.mp (vertexMem.mp hy)
    rw [List.mem_singleton]
    exact (hl _ hy' he).resolve_left (fun h => hb (h ▸ he))
  have he : degreeIn R S x=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨y,hy⟩ := cardPos h
    obtain ⟨ha,_,hy'⟩ := indAdj.mp hy
    rcases hl _ hy' ha with rfl|rfl <;> contradiction
  exact ⟨.inr (.inr he),by omega⟩

theorem oldPairFirst (hr : Reserved c R u v (allV n)) (h2 : 2 ∈ F) (hs : F.sum=7)
    (hpa : free u v p) (hqa : free u v q) (hpq : adj R p q)
    (hl : adj R u x ∨ adj R v x)
    (hP : pathOn R (free u v) [x,b,a]) (hh : inside (verts [x,b,a]) (free p q)) :
    HasRainbowCopy c F := by
  have ht : pathOn R (verts [x,b,a]) [x,b,a] :=
    ⟨hP.1,hP.2.1,fun _ h => h,hP.2.2.2⟩
  rcases hl with h|h
  · exact appendFormerPair hr.full (adjSym hr.pair) hpq ⟨hpa.2,hpa.1⟩ ⟨hqa.2,hqa.1⟩
      h ht rfl (by rw [free_symm];exact hP.2.2.1) hh h2 (by simp [hs])
  exact appendFormerPair hr.full hr.pair hpq hpa hqa h ht rfl hP.2.2.1 hh h2 (by simp [hs])

theorem armFour (hr : Reserved c R u v (allV n)) (h2 : 2 ∈ F) (ht : F.sum = 7)
    (hk : 8+spanExtra F ≤ UsesColors c) (hm : card (free u v)=5)
    (hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z)
    (hn : ¬hasPath R (free u v) 5)
    (hp : pathOn R (free u v) [a,b,p,q]) (hx : free u v x)
    (hx' : x ∉ [a,b,p,q]) (hb : adj R x b) : HasRainbowCopy c F := by
  have h1 := indexAdj (i:=0) (x:=a) (y:=b) hp.2.2.2 hp.2.1 rfl rfl
  have h2' := indexAdj (i:=1) (x:=b) (y:=p) hp.2.2.2 hp.2.1 rfl rfl
  have h3 := indexAdj (i:=2) (x:=p) (y:=q) hp.2.2.2 hp.2.1 rfl rfl
  have ha := hp.2.2.1 a (by simp [verts])
  have hb' := hp.2.2.1 b (by simp [verts])
  have hpa := hp.2.2.1 p (by simp [verts])
  have hqa := hp.2.2.1 q (by simp [verts])
  have hl := (leafFour hm hn hp hx hx').2
  have ht' := hp.2.1
  simp at hx' ht'
  have hP := path3 hx hb' ha hb (adjSym h1) hx'.1
  have hin : inside (verts [x,b,a]) (free p q) := by
    intro y hy; simp [verts] at hy; unfold free; grind
  by_cases htr : 3 ∈ F
  · exact threePack hr.full hr.pair hP (path2 hpa hqa h3)
      (fun y h h' => by have := hin y h;simp [verts] at h';unfold free at this;grind)
      h2 htr (by decide) rfl (by simp [ht])
  have h4 := path4 hx hb' hpa hqa hb h2' h3 (by grind) (by grind) (by grind)
  have hl' := (leafFour hm hn h4 ha (by simp;grind)).2
  have hD : countIn R (free u v) + 4 ≤ UsesColors c := by
    obtain ⟨i,y,hy,hi,hj,hd',he⟩ := pathIndex (S:=free u v) (G:=R) (by omega)
      (by rw [hm];exact hn)
    have := hd y hy
    rw [hm,show i=2 by omega] at he
    change _ ≤ 5 at he
    simp only [spanExtra,htr,ite_false] at hk
    omega
  have hsize : 2 ≤ card (verts [x,a]) := by rw [cardList (by simp [hx'.1])];simp
  obtain ⟨t,hmem,hadj⟩ := reachesReserve (i:=2) hr hD (by decide)
    (by intro t ht;simp [verts] at ht;rcases ht with rfl|rfl<;>assumption)
    hsize (by intro t ht;simp [verts] at ht;rcases ht with rfl|rfl<;>assumption)
  simp [verts] at hmem
  rcases hmem with ht'|ht' <;> subst t
  · exact oldPairFirst hr h2 (by assumption) hpa hqa h3 hadj hP hin
  exact oldPairFirst hr h2 (by assumption) hpa hqa h3 hadj (x:=a) (a:=x) (b:=b) (pathReverse hP)
    (fun _ h => hin _ (List.mem_reverse.mp h))


theorem sevenForce (hr : Reserved c R u v (allV n)) (h2 : 2 ∈ F) (ht : F.sum = 7)
    (hk : 8+spanExtra F ≤ UsesColors c) (hm : card (free u v)=5) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro hno
  have hn : ¬hasPath R (free u v) 5 :=
    fun hp => hno (pathAndPair hr.full hr.pair h2 hp ht.symm)
  have hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z := by
    intro z hz
    apply Nat.le_of_not_gt
    intro h
    exact hno (spanSevenIso hr hm h2 ht hk hz (by omega))
  have hc := mustConnectFive hr h2 ht hk hm hd hno
  by_cases hh : hasPath R (free u v) 4
  · obtain ⟨P,hP,hl⟩ := hh
    obtain ⟨a,b,p,q,rfl⟩ : ∃ a b p q, P=[a,b,p,q] := by
      match P with
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
      | [a,b,p,q] => exact ⟨_,_,_,_,rfl⟩
    have h1 := cardSubtract hP.2.2.1
    rw [cardList hP.2.1,hl] at h1
    obtain ⟨x,hx,hx'⟩ := cardPos (S:=diffV (free u v) (verts [a,b,p,q])) (by omega)
    rcases (leafFour hm hn hP hx hx').1 with h|h|h
    · exact hno (armFour hr h2 ht hk hm hd hn hP hx hx' h)
    · exact hno (armFour (a:=q) (p:=b) (q:=a) hr h2 ht hk hm hd hn
        (pathReverse hP) hx (fun h => hx' (List.mem_reverse.mp h)) h)
    have := hd x hx
    omega
  obtain ⟨⟨a,ha,_,hi⟩,he⟩ := longestThreeStar hc (by omega)
    (diracPath hc hd (by decide) (by omega) (by decide)) hh
  have hA : ∀ z, without (free u v) a z → degreeIn R (free u v) z ≤ 1 := by
    intro z hz
    apply lenSubset (r:=[a]) (distinctVertices _)
    intro w hw
    rw [List.mem_singleton]
    obtain ⟨⟨e,he',hg⟩,_,hws⟩ := indAdj.mp (vertexMem.mp hw)
    apply Classical.byContradiction
    intro hn'
    apply hi e _ hg
    have hw' : without (free u v) a w := ⟨hws,hn'⟩
    rcases pairVertices he' with h|h <;> unfold endsIn <;> grind
  have hf := fewLow (i:=2) hr (by omega) (by decide) (A:=without (free u v) a)
    (fun _ h => h.1) hA
  have := removeOneCard ha
  omega

theorem spanSeven (h : IsMixed F) (h2 : 2 ∈ F) (ht : F.sum=7) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  rw [mixedValue_spanning h2]
  apply arBound.mpr
  intro c hn
  change UsesColors c ≤ chooseTwo (F.sum-3) + 1 + spanExtra F
  apply Nat.le_of_not_gt
  intro hk
  rw [show F.sum-3=4 by omega] at hk
  change 6+1+_ < _ at hk
  obtain ⟨R,u,v,hr⟩ := getReserve c (by omega)
  have := free_card (adjNe hr.pair)
  exact hn (sevenForce hr h2 ht (by omega) (by omega))




end
end MixedForest
