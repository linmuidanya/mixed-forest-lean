import MixedForest.PathClosed

/-!
# Alternating two odd pieces

Only two outer rows need arbitrary neighborhoods. Every other row
meets every hub. The two prescribed entry hubs must be distinct.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U : VSet n} {a b z : Fin n} {i j : Nat}

def fullCut (G : Graph n) (A B : VSet n) : Prop :=
  ∀ x y, A x → B y → adj G x y

theorem fullCut.symm (h : fullCut G A B) : fullCut G B A :=
  fun i j hi hj => adjSym (h j i hj hi)

theorem fullCut.small (h : fullCut G A B) (ha : inside S A) (hb : inside T B) :
    fullCut G S T := fun _ _ hi hj => h _ _ (ha _ hi) (hb _ hj)

theorem fullCut.apart (h : fullCut G A B) : apart A B :=
  fun _ ha hb => adjNe (h _ _ ha hb) rfl

theorem onUnion (ha : inside A S) (hb : inside B S) :
    inside (unionV A B) S := fun x h => h.elim (ha x) (hb x)

theorem startFull (G : Graph n) {A B : VSet n} {x : Fin n}
    (ha : B x) (hcut : fullCut G A B)
    (h1 : card A ≤ card B) (h2 : card B ≤ card A + 1) :
    ∃ P, pathOn G (unionV B A) P ∧ P.head? = some x ∧ P.length = card B + card A := by
  have hh := removeOneCard ha
  by_cases h : 0 < card A
  · obtain ⟨y,hy⟩ := cardPos h
    obtain ⟨Q,hq,h0,hl⟩ := startFull G hy (A:=without B x)
      (hcut.symm.small (fun _ hx => hx.1) (fun _ h => h)) (by omega) (by omega)
    have hx : x ∉ Q := by
      intro h
      exact (hq.2.2.1 x h).elim (fun h => hcut.apart _ h ha) (fun h => h.2 rfl)
    have hi : inside (unionV A (without B x)) (unionV B A) :=
      fun _ h => h.elim Or.inr (fun h => .inl h.1)
    exact ⟨x::Q,pathPrepend (pathWiden hq hi) h0 (adjSym (hcut y x hy ha)) (.inl ha) hx,
      rfl,by rw [List.length_cons];omega⟩
  refine ⟨[x],⟨by simp,by simp,?_,?_⟩,rfl,by rw [List.length_singleton];omega⟩
  · intro i hi
    rw [show i=x from List.mem_singleton.mp hi]
    exact .inl ha
  intro e he
  simp [pathGraph,onEdges,pathEdges] at he
termination_by card A + card B
decreasing_by omega

theorem selectEnds (hx : A x) (hy : A y) (hne : x ≠ y)
    (hk : 1 ≤ k) (hk' : k < card A) :
    ∃ U, inside U A ∧ card U = k ∧ U x ∧ ¬U y := by
  have hh := removeOneCard hx
  have ht := removeOneCard (X:=without A x) (x:=y) ⟨hy,hne.symm⟩
  obtain ⟨B,hb,hl⟩ := smallerSet (A:=without (without A x) y) (k:=k-1) (by omega)
  let U : VSet n := fun v => v=x ∨ B v
  have hu : U x := .inl rfl
  have he : without U x = B := by
    funext z
    exact propext ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,(hb z h).1.2⟩⟩
  have hc := removeOneCard hu
  rw [he,hl] at hc
  exact ⟨U,fun v h => h.elim (fun e => e.symm ▸ hx) (fun h => (hb v h).1.1),
    by omega,hu,fun h => h.elim hne.symm (fun h => (hb y h).2 rfl)⟩

theorem twoBeginnings (hf : fullCut G A B) (hsub : inside A S) (hb : inside B S)
    (he : card A=card B) (hx : B x) (hy : B y) (hne : x≠y)
    (hj : 1 ≤ j) (hj' : j < card B) :
    ∃ P Q, pathOn G S P ∧ pathOn G S Q ∧ apart (verts P) (verts Q) ∧
      inside (verts P) (unionV A B) ∧ inside (verts Q) (unionV A B) ∧
      P.head? = some x ∧ Q.head? = some y ∧
      P.length = 2*j ∧ Q.length + 2*j = 2*card B := by
  obtain ⟨B',hb',hB,hx',hy'⟩ := selectEnds hx hy hne hj hj'
  obtain ⟨A',ha',hA⟩ := smallerSet (A:=A) (k:=j) (by omega)
  have h1 := cardSubtract hb'
  have h2 := cardSubtract ha'
  obtain ⟨P,hp,hph,hpl⟩ := startFull G hx' (hf.small ha' hb') (by omega) (by omega)
  obtain ⟨Q,hq,hqh,hql⟩ := startFull G (B:=diffV B B') (A:=diffV A A')
    (x:=y) ⟨hy,hy'⟩ (hf.small (fun _ h => h.1) (fun _ h => h.1)) (by omega) (by omega)
  have hpi : inside (verts P) (unionV A B) :=
    fun i h => (hp.2.2.1 i h).elim (fun h => .inr (hb' i h)) (fun h => .inl (ha' i h))
  have hqi : inside (verts Q) (unionV A B) :=
    fun i h => (hq.2.2.1 i h).elim (fun h => .inr h.1) (fun h => .inl h.1)
  refine ⟨P,Q,pathWiden hp (fun i h => (onUnion hsub hb) i
    (h.elim (fun h => .inr (hb' i h)) (fun h => .inl (ha' i h)))),
    pathWiden hq (fun i h => onUnion hsub hb i (h.elim (fun h => .inr h.1) (fun h => .inl h.1))),
    ?_,hpi,hqi,hph,hqh,by omega,by omega⟩
  intro v hv hw
  rcases hp.2.2.1 _ hv with h | h <;> rcases hq.2.2.1 _ hw with h'|h'
  · exact h'.2 h
  · exact hf.apart _ h'.1 (hb' _ h)
  · exact hf.apart _ (ha' _ h) h'.1
  · exact h'.2 h

theorem alternatingTwo (hf : fullCut G A B) (ha : inside A S) (hb : inside B S)
    (he : card A=card B) (hs : card B + 1 = i)
    (hx : B x) (hy : B y) (hne : x ≠ y)
    (hu : S u) (hv : S v) (huv : u ≠ v)
    (hu' : ¬unionV A B u) (hv' : ¬unionV A B v) (hux : adj G u x) (hvy : adj G v y)
    (ho : j%2=1) (hj : 3 ≤ j) (hk : j+3 ≤ 2*i) :
    ∃ P Q, pathOn G S P ∧ pathOn G S Q ∧
      apart (verts P) (verts Q) ∧ P.length = j ∧ Q.length + j = 2*i := by
  obtain ⟨P,Q,hp,hq,hd,hpi,hqi,hph,hqh,hpl,hql⟩ :=
    twoBeginnings hf ha hb he hx hy hne (show 1 ≤ j/2 by omega) (by omega)
  refine ⟨u::P,v::Q,pathPrepend hp hph hux hu (fun h => hu' (hpi u h)),
    pathPrepend hq hqh hvy hv (fun h => hv' (hqi v h)),?_,
    by rw [List.length_cons];omega,by rw [List.length_cons];omega⟩
  intro z hz hw
  rcases List.mem_cons.mp hz with rfl|h
  · exact (List.mem_cons.mp hw).elim huv (fun h => hu' (hqi _ h))
  rcases List.mem_cons.mp hw with rfl|h'
  · exact hv' (hpi _ h)
  exact hd _ h h'


theorem splitEdges (G : Graph n) (ha : inside A S) :
    countIn G S = countIn G A + countIn G (diffV S A) + size (bipart G A (diffV S A)) := by
  let D := diffV S A
  let H : Graph n := fun e => induced G A e ∨ induced G D e
  have hh := splitSize H (induced G A) (induced G D) (fun _ => Iff.rfl)
    (fun _ h h' => h'.2.1.2 h.2.1)
  unfold countIn
  change _ = _ + size (induced G D) + _
  rw [←hh]
  apply splitSize
  · intro e
    have h1 := ha e.val.1
    have h2 := ha e.val.2
    unfold H D bipart induced endsIn diffV
    grind
  intro e
  unfold H D bipart induced endsIn diffV
  grind

def into (G : Graph n) (B : VSet n) (x : Fin n) : VSet n :=
  fun y => B y ∧ adj G x y

theorem intoCap (G : Graph n) (B : VSet n) (x : Fin n) :
    card (into G B x) ≤ card B := cardMono fun _ h => h.1

theorem intoFull (hd : card B ≤ card (into G B x)) (hy : B y) : adj G x y :=
  Classical.byContradiction fun hn =>
    Nat.not_lt_of_ge hd (cardStrict (fun _ h => h.1) hy (fun h => hn h.2))

theorem cutPrice (ha : apart A B) (hx : A x)
    (hd : card A*card B ≤ size (bipart G A B)+k) :
    card B ≤ card (into G B x) + k := by
  have hl := removeOneCard hx
  have hh := bipartMax G (X:=without A x) (Y:=B) (fun _ h => ha _ h.1)
  rw [fklvSplit G ha hx,←hl,Nat.succ_mul] at hd
  unfold into
  omega

theorem completeOfPrice (ha : apart A B) (hd : card A*card B ≤ size (bipart G A B)) :
    fullCut G A B := by
  intro x y hx hy
  exact intoFull (cutPrice (k:=0) ha hx hd) hy

theorem takeWorst (ha : apart A B) (hp : 0 < card A)
    (hd : card A*card B ≤ size (bipart G A B)+k+1) :
    ∃ x, A x ∧ card (without A x)*card B ≤ size (bipart G (without A x) B)+k := by
  by_cases hh : ∃ x, A x ∧ card (into G B x) < card B
  · obtain ⟨x,hx,ht⟩ := hh
    refine ⟨x,hx,?_⟩
    rw [fklvSplit G ha hx,←removeOneCard hx,Nat.succ_mul] at hd
    unfold into at ht
    omega
  obtain ⟨x,hx⟩ := cardPos hp
  refine ⟨x,hx,?_⟩
  have hfull : fullCut G (without A x) B := fun i _ hi hy =>
    intoFull (Nat.le_of_not_gt fun hn => hh ⟨i,hi.1,hn⟩) hy
  rw [fklvFull hfull.apart hfull]
  omega

theorem distinctTwo (h1 : 1 ≤ card A) (h2 : 1 ≤ card B) (hl : 3 ≤ card A + card B) :
    ∃ a b, A a ∧ B b ∧ a ≠ b := by
  obtain ⟨x,hx⟩ := cardPos h1
  obtain ⟨y,hy⟩ := cardPos h2
  by_cases h : x=y
  · subst y
    by_cases ha : 2 ≤ card A
    · have h3 := removeOneCard hx
      obtain ⟨z,hz⟩ := cardPos (S:=without A x) (by omega)
      exact ⟨z,x,hz.1,hy,hz.2⟩
    have h3 := removeOneCard hy
    obtain ⟨z,hz⟩ := cardPos (S:=without B x) (by omega)
    exact ⟨x,z,hx,hz.1,hz.2.symm⟩
  exact ⟨x,y,hx,hy,h⟩

theorem twoMisses (ha : apart A B) (hl : 2 ≤ card A) (hb : 3 ≤ card B)
    (hd : card A*card B ≤ size (bipart G A B)+2) :
    ∃ u v x y, A u ∧ A v ∧ u ≠ v ∧ B x ∧ B y ∧ x ≠ y ∧ adj G u x ∧ adj G v y ∧
      fullCut G (without (without A u) v) B := by
  obtain ⟨u,hu,h1⟩ := takeWorst (k:=1) ha (by omega) hd
  have h3 := removeOneCard hu
  have ha' : apart (without A u) B := fun _ h => ha _ h.1
  obtain ⟨v,hv,h2⟩ := takeWorst (k:=0) ha' (by omega) h1
  have hu' := cutPrice ha hu hd
  have hv' := cutPrice ha' hv h1
  obtain ⟨x,y,hx,hy,hxy⟩ := distinctTwo (A:=into G B u) (B:=into G B v)
    (by omega) (by omega) (by omega)
  exact ⟨u,v,x,y,hu,hv.1,hv.2.symm,hx.1,hy.1,hxy,hx.2,hy.2,
    completeOfPrice (fun _ h => ha' _ h.1) h2⟩


theorem packLow (h : IsMixed F) (h2 : 2 ∈ F) (hs : F.sum=2*i+2)
    (hr : rep c R) (ha : adj R a b)
    (hi : 4 ≤ i) (hA : inside A (free a b)) (hB : inside B (free a b))
    (hab : apart A B) (hcA : card A=i+1) (hcB : card B=i-1)
    (hd : card A*card B ≤ size (bipart R A B)+2) :
    HasRainbowCopy c F := by
  obtain ⟨u,v,x,y,hu,hv,huv,hx,hy,hxy,hux,hvy,hfull⟩ :=
    twoMisses hab (by omega) (by omega) hd
  have h1 := removeOneCard hu
  have h2' := removeOneCard (X:=without A u) (x:=v) ⟨hv,huv.symm⟩
  obtain ⟨j,hj,ho,hl,hl'⟩ := chooseOddSplit h h2 hs
  obtain ⟨P,Q,hp,hq,hd',hpl,hql⟩ := alternatingTwo hfull
    (fun _ h => hA _ h.1.1) hB (by omega) (i:=i) (by omega)
    hx hy hxy (hA u hu) (hA v hv) huv
    (fun h => h.elim (fun h => h.1.2 rfl) (hab u hu))
    (fun h => h.elim (fun h => h.2 rfl) (hab v hv)) hux hvy ho hl hl'
  exact threePack hr ha hp hq hd' h2 hj (by omega) hpl (by omega)

theorem budgetLow (ha : inside A S)
    (hd : ∀ x, A x → degreeIn G S x ≤ k) (hB : card (diffV S A)=k)
    (he : chooseTwo k + k*card A ≤ countIn G S + j) :
    countIn G A ≤ j ∧
      card A*card (diffV S A) ≤ size (bipart G A (diffV S A)) + j + countIn G A := by
  have hq := countCap G (diffV S A)
  have ht := lowCharge ha hd
  have hu := splitEdges G ha
  rw [hB] at hq ⊢
  rw [Nat.mul_comm (card A) k]
  omega

theorem spanTwelve (h : IsMixed F) (h2 : 2 ∈ F) (hl : 12 ≤ F.sum) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  by_cases hh : 13 ≤ F.sum
  · exact spanningThirteen h h2 hh
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  rw [mixedValue_spanning h2]
  apply arBound.mpr
  intro d hno
  change UsesColors d ≤ chooseTwo (F.sum-3) + 1 + spanExtra F
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨R,u,v,hr⟩ := getReserve d (by omega)
  have hm : card (free u v)=10 := by have := free_card (adjNe hr.pair); omega
  have hs : F.sum=12 := by omega
  rw [show F.sum-3=9 by omega] at ht
  change 36+1+spanExtra F < _ at ht
  have hf : ¬hasPath R (free u v) (card (free u v)) := fun h =>
    hno (pathAndPair hr.full hr.pair h2 h (by omega))
  obtain ⟨i,A,B,hi,hii,ha,hA,hAd,hb,hB,hBd⟩ := smallSets (by omega) hf
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have hd := hAd x hx
  have hp := hr.price trivial (ha x hx)
  have he := countRemoveLow ha (Nat.le_of_eq hA.symm) hAd
  have hi' : i=5 := by
    have hr' : 2 ≤ i := by
      apply Nat.le_of_not_gt
      intro h1
      exact hno (isolatedFinish hr h2 rfl (by omega)
        (by rw [show F.sum-3=9 by omega];change 36+2+_ ≤ _;omega) (ha _ hx) (by omega))
    have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rw [hm] at he
    rcases this with rfl|rfl|rfl|rfl <;> first | rfl | (simp [chooseTwo] at he;omega)
  rw [hi'] at hB hBd hd
  by_cases hd' : countIn R (free u v) + 10 ≤ UsesColors d
  · exact hno (spanningPriceMin (i:=5) h h2 hs hr hm (by decide)
      (by change 36 + 2 ≤ _;omega) hd' (by omega))
  have hl := cardSubtract hb
  rw [hm] at hBd hB
  have hcard : card (diffV (free u v) B)=4 := by omega
  have hbudget : chooseTwo (10-5-1)+(10-5-1)*card B ≤ countIn R (free u v)+1 := by
    change 6+4*card B ≤ _; omega
  obtain ⟨h1,h2'⟩ := budgetLow hb hBd hcard hbudget
  exact hno (packLow (i:=5) h h2 hs hr.full hr.pair (by decide) hb (fun _ h => h.1)
    (fun _ h h' => h'.2 h) (by omega) hcard (by omega))

end
end MixedForest
