import MixedForest.LargeHost

/-! # Paths in a restricted representative -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {B : VSet n} {P Q : WalkList n} {i j : Nat}

theorem restrictPath (hp : pathOn G S P) : pathOn (induced G S) S P := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,fun e he => ⟨hp.2.2.2 _ he,?_⟩⟩
  exact ⟨hp.2.2.1 _ (pathEnds he _ (.inl rfl)),hp.2.2.1 _ (pathEnds he _ (.inr rfl))⟩

theorem forgetPath (hp : pathOn (induced G S) T P) : pathOn G T P :=
  MixedForest.pathLift hp fun _ h => h.1

theorem supportPath (hp : pathOn (induced G S) (allV n) P) (hl : 2 ≤ P.length) :
    pathOn G S P := by
  obtain ⟨a,b,t,he⟩ : ∃ a b t, P=a::b::t := by
    cases P with
    | nil => simp at hl
    | cons a P => cases P with
      | nil => simp at hl
      | cons b t => exact ⟨a,b,t,rfl⟩
  subst P
  have ha := (indAdj.mp (headAdj hp)).2.1
  have ht := propagate (pathVertexConnected hp)
    (show verts (a::b::t) a by simp [verts]) ha
    (fun _ _ _ _ _ h => (indAdj.mp h).2.2)
  exact ⟨hp.1,hp.2.1,ht,(forgetPath hp).2.2.2⟩

theorem inducedComponent (hc : connected G S) :
    component (induced G S) (allV n) S := by
  refine ⟨fun _ _ => trivial,⟨hc.1,?_⟩,fun _ _ _ _ h => (indAdj.mp h).2.2⟩
  intro x y hx hy
  obtain ⟨P,hp,hh,ht⟩ := hc.2 _ _ hx hy
  exact ⟨P,restrictPath hp,hh,ht⟩

theorem diracPath (hc : connected G S) (hd : ∀ x, S x → k ≤ degreeIn G S x)
    (hh : 0 < i) (hl : i ≤ card S) (hi : i ≤ 2*k+1) : hasPath G S i := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨P,hp⟩ := getLongest (induced G S) hx
  have hj : i ≤ P.length := by
    apply Nat.le_of_not_gt
    intro hn
    have h1 := List.head?_eq_some_head hp.1.1
    have h2 := List.getLast?_eq_some_getLast hp.1.1
    have h3 := hd _ (hp.1.2.2.1 _ (List.mem_of_head? h1))
    have h4 := hd _ (hp.1.2.2.1 _ (List.mem_of_getLast? h2))
    unfold degreeIn at h3 h4
    have hcomp := inducedComponent hc
    obtain ⟨Q,a,b,hq,he,hh,ht,ha⟩ := closeLongest hcomp hp h1 h2 (by omega)
    have h5 := longestSpans hcomp.2.1 hq hh ht ha
    rw [←he.length_eq] at h5
    omega
  exact pathLengthDown (forgetPath hp.1) hh hj

theorem connectedTwoHalves (hs : card S = 2*i) (hi : 1 ≤ i)
    (hd : ∀ x, S x → i-1 ≤ degreeIn G S x)
    (he : 2*chooseTwo i < countIn G S) : connected G S := by
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨B,hb,hy⟩ := componentAt G hx
  have hle : i ≤ card B := by
    have hl := hd x hx
    rw [restrictDegree hb.1 (compClosed hb) hy] at hl
    have := degree_lt_card G hy
    omega
  by_cases ho : ∃ y, diffV S B y
  · obtain ⟨y,ht⟩ := ho
    have hl := hd y ht.1
    rw [restrictDegree (T:=diffV S B) (fun _ h => h.1) (diffClosed hb) ht] at hl
    have := degree_lt_card G ht
    obtain ⟨h1,h2⟩ := componentSplit hb
    have hB := countCap G B
    have hC := countCap G (diffV S B)
    rw [show card B=i by omega] at hB
    rw [show card (diffV S B)=i by omega] at hC
    omega
  have hEq : B=S := by
    funext y
    exact propext ⟨hb.1 _,fun h => Classical.byContradiction fun hn => ho ⟨y,h,hn⟩⟩
  rw [← hEq]
  exact hb.2.1

theorem pathDivide (hp : pathOn G S P) (ha : 1 ≤ i) (hb : i < P.length) :
    pathOn G S (P.take i) ∧ pathOn G S (P.drop i) ∧
      apart (verts (P.take i)) (verts (P.drop i)) := by
  have he := List.take_append_drop i P
  have hq : pathOn G S (P.take i ++ P.drop i) := by rw [he];exact hp
  obtain ⟨hn,hm,hd⟩ := List.nodup_append.mp hq.2.1
  obtain ⟨ht,hu⟩ := linkSplit hq.2.2.2
  refine ⟨⟨?_,hn,fun _ h => hp.2.2.1 _ (List.mem_of_mem_take h),ht⟩,
    ⟨?_,hm,fun _ h => hp.2.2.1 _ (List.mem_of_mem_drop h),hu⟩,fun _ h h' => hd _ h _ h' rfl⟩
  · exact List.length_pos_iff.mp (by rw [List.length_take];omega)
  exact List.length_pos_iff.mp (by rw [List.length_drop];omega)

/-- The one omitted vertex in an even-order component restores any
odd break in its long path. Both resulting paths have prescribed order. -/
theorem oddBreak (hs : card S = 2*i) (hi : 3 ≤ i)
    (hd : ∀ x, S x → i-1 ≤ degreeIn G S x)
    (he : 2*chooseTwo i < countIn G S)
    (hno : ¬hasPath G S (2*i)) (hj : j%2=1) (hj' : 3 ≤ j) (hk : j < 2*i) :
    ∃ P Q, pathOn G S P ∧ pathOn G S Q ∧
      apart (verts P) (verts Q) ∧ P.length = j ∧ Q.length + j = 2*i := by
  have hc := connectedTwoHalves hs (by omega) hd he
  obtain ⟨P,hp,hl⟩ := diracPath hc hd (show 0 < 2*i-1 by omega) (by omega) (by omega)
  have hh := cardSubtract hp.2.2.1
  rw [cardList hp.2.1] at hh
  obtain ⟨x,hx,hx'⟩ := cardPos (S:=diffV S (verts P)) (by omega)
  have hin : inside (neighbors (induced G S) x) (verts P) := by
    intro y hy
    apply Classical.byContradiction
    intro hm
    have hbt := removeOneCard (X:=diffV S (verts P)) (x:=x) ⟨hx,hx'⟩
    have hyy : without (diffV S (verts P)) x y :=
      ⟨⟨(indAdj.mp hy).2.2,hm⟩,(adjNe hy).symm⟩
    have hpos : 0 < card (without (diffV S (verts P)) x) :=
      List.length_pos_of_mem (vertexMem.mpr hyy)
    omega
  have hno' : ¬hasPath (induced G S) (allV n) (2*i) := by
    rintro ⟨Q,hq,hq'⟩
    exact hno ⟨Q,supportPath hq (by omega),hq'⟩
  have halt := forcedAlternate hi (pathWiden (restrictPath hp) (fun _ _ => trivial)) hl
    (hd _ hx) hx' hin hno'
  let z := P[j-1-1]'(by omega)
  have hz : P[j-1-1]? = some z := List.getElem?_eq_getElem _
  have hza : neighbors (induced G S) x z := by
    rw [halt]
    exact placeEven hl hz (by omega)
  have he' : (P.take (j-1)).getLast? = some z := by
    rw [List.getLast?_take,ite_eq_right (by omega),hz]
    rfl
  obtain ⟨hA,hB,hD⟩ := pathDivide (i:=j-1) hp (by omega) (by omega)
  have hC := pathSnoc hA he' (adjSym (indAdj.mp hza).1) hx
    (fun h => hx' (List.mem_of_mem_take h))
  refine ⟨_,_,hC,hB,?_,?_,?_⟩
  · intro a ha hb
    rcases List.mem_append.mp ha with h | h
    · exact hD _ h hb
    rw [List.mem_singleton] at h
    subst a
    exact hx' (List.mem_of_mem_drop hb)
  · simp [List.length_take];omega
  rw [List.length_drop]; omega


/-- Reserve the actual component of order two and cut the residual
second path at every remaining component boundary. -/
theorem threePack (hr : rep c R) (ha : adj R u v)
    (hp : pathOn R (free u v) P) (hq : pathOn R (free u v) Q)
    (hd : apart (verts P) (verts Q)) (h2 : 2 ∈ F) (hj : j ∈ F)
    (hne : j ≠ 2) (hl : P.length=j) (ht : Q.length+j+2=F.sum) :
    HasRainbowCopy c F := by
  have hperm := List.perm_cons_erase h2
  have hmem := (List.mem_cons.mp (hperm.mem_iff.mp hj)).resolve_left hne
  have hperm' := hperm.trans ((List.perm_cons_erase hmem).cons 2)
  have hs := perm_total hperm'
  rw [List.sum_cons,List.sum_cons] at hs
  obtain ⟨ps,hps,hpQ,hsub⟩ := cutPath ((F.erase 2).erase j) Q (by omega)
  apply repCopy hr
  apply permCopy hperm'.symm
  refine ⟨[u,v]::P::ps,⟨by simp [hps,hl],?_⟩,?_⟩
  · simp only [List.flatten_cons,hpQ,List.nodup_append]
    refine ⟨by simp [adjNe ha],⟨hp.2.1,hq.2.1,?_⟩,?_⟩
    · rintro a h b h' rfl
      exact hd _ h h'
    rintro a h b h' rfl
    have hm : free u v a :=
      (List.mem_append.mp h').elim (hp.2.2.1 _) (hq.2.2.1 _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim hm.1 hm.2
  intro e he
  simp only [onEdges,List.flatMap_cons,List.mem_append] at he
  exact he.elim ((pathOfAdj ha).2.2.2 _) (fun h =>
    h.elim (hp.2.2.2 _) (fun h' => hq.2.2.2 _ (hsub _ h')))

theorem chooseOddSplit (h : IsMixed F) (h2 : 2 ∈ F)
    (hs : F.sum = 2*i+2) :
    ∃ j ∈ F, j%2=1 ∧ 3 ≤ j ∧ j+3 ≤ 2*i := by
  obtain ⟨j,hj,ho⟩ := h.2.1
  have hp := List.perm_cons_erase h2
  have ht := List.perm_cons_erase
    ((List.mem_cons.mp (hp.mem_iff.mp hj)).resolve_left (by omega))
  have pp := hp.trans (ht.cons 2)
  let L := (F.erase 2).erase j
  have he : F.sum = 2+(j+L.sum) := perm_total pp
  have hq : ∀ a ∈ L, 2 ≤ a := fun a ha => h.1 _ (pp.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
  have hlow : 2 ≤ L.sum := by
    generalize h' : L = W at hq he ⊢
    cases W with
    | nil => rw [List.sum_nil] at he;omega
    | cons a t =>
      have := hq a (by simp)
      rw [List.sum_cons];omega
  have := h.1 _ hj
  exact ⟨j,hj,ho,by omega,by omega⟩

theorem spanningMin (hf : IsMixed F) (h2 : 2 ∈ F) (hs : F.sum = 2*i+2)
    (hr : rep c R) (ha : adj R u v)
    (hm : card (free u v)=2*i) (hi : 3 ≤ i)
    (hd : ∀ x, free u v x → i-1 ≤ degreeIn R (free u v) x)
    (he : 2*chooseTwo i < countIn R (free u v)) :
    HasRainbowCopy c F := by
  by_cases hpath : hasPath R (free u v) (2*i)
  · exact pathAndPair hr ha h2 hpath hs.symm
  obtain ⟨j,hj,ho,hj',hk⟩ := chooseOddSplit hf h2 hs
  obtain ⟨P,Q,hp,hq,hd',hl,ht⟩ := oddBreak hm hi hd he hpath ho hj' (by omega)
  exact threePack hr ha hp hq hd' h2 hj (by omega) hl (by omega)


theorem spanningPriceMin (hf : IsMixed F) (h2 : 2 ∈ F) (hs : F.sum = 2*i+2)
    (hr : Reserved c R u v (allV n)) (hm : card (free u v)=2*i)
    (hi : 4 ≤ i)
    (hk : chooseTwo (2*i-1) + 2 ≤ UsesColors c)
    (hp : countIn R (free u v) + 2*i ≤ UsesColors c)
    (hd : UsesColors c ≤ countIn R (free u v) + 2*i+1) :
    HasRainbowCopy c F := by
  refine spanningMin hf h2 hs hr.full hr.pair hm (by omega) ?_ ?_
  · intro x hx
    have := hr.price trivial hx
    omega
  have h1 := twiceChoose (2*i-1)
  have h2 := twiceChoose i
  have h3 := Nat.mul_le_mul_right i hi
  have h4 := congrArg (·*(2*i-1)) (show 2*i-1+1=2*i by omega)
  have h5 := congrArg (i*·) (show 2*i-1+1=2*i by omega)
  grind

theorem spanningThirteen (h : IsMixed F) (h2 : 2 ∈ F) (hl : 13 ≤ F.sum) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  by_cases hi : 15 ≤ F.sum
  · exact spanningLarge h h2 hi
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  rw [mixedValue_spanning h2]
  apply arBound.mpr
  intro d hno
  change UsesColors d ≤ chooseTwo (F.sum-3) + 1 + spanExtra F
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨R,u,v,hr⟩ := getReserve d (by omega)
  obtain ⟨i,r,x,hx,hi',hs,hd,he,hc⟩ := spanningObstruction hr h2 rfl (by omega) (by omega) hno
  have hf : i=6 ∧ r=0 := by
    have : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp at hc <;> omega
  obtain ⟨rfl,rfl⟩ := hf
  have hh := hr.price trivial hx
  have hm := free_card (adjNe hr.pair)
  rw [show F.sum - 3 = 11 by omega] at ht
  change 55+1+spanExtra F < _ at ht
  change countIn R _ ≤ 15 + 6*(6-1) at he
  exact hno (spanningPriceMin (i:=6) h h2 hs hr (by omega) (by decide)
    (by change 55+2 ≤ _; omega) (by omega) (by omega))

end
end MixedForest
