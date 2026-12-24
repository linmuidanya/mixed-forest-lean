import MixedForest.Reserve
import EvenForest.CycleCore

/-!
# A degree-sequence obstruction for a path

Following Chvátal's closure argument, complete the graph maximally without a
spanning cycle and maximize the degree sum at a nonedge. We use the cone to
obtain a statement about paths. All degree and cardinality tests are on S.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}


theorem countCap (G : Graph n) (S : VSet n) : countIn G S ≤ chooseTwo (card S) := by
  rw [← cliqueCount]
  exact CycleBound.monoSize fun _ h => h.2

theorem degreeCap (G : Graph n) (S : VSet n) (x : Fin n) :
    degreeIn G S x ≤ card S :=
  cardMono (S := neighbors (induced G S) x) fun _ h => (indAdj.mp h).2.2

theorem degree_lt_card (G : Graph n) (hx : S x) : degreeIn G S x < card S := by
  have h : inside (neighbors (induced G S) x) (without S x) :=
    fun _ ha => ⟨(indAdj.mp ha).2.2,(adjNe ha).symm⟩
  have hc : degreeIn G S x ≤ card (without S x) := cardMono h
  have := removeOneCard hx
  omega

theorem countRemoveLow {A : VSet n} {i d : Nat} (ha : inside A S)
    (hl : i ≤ card A) (hd : ∀ x, A x → degreeIn G S x ≤ d) :
    countIn G S ≤ chooseTwo (card S - i) + i*d := by
  induction i generalizing A S with
  | zero => simpa using countCap G S
  | succ i ih =>
    obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
    have h1 := removeOneCard hx
    have h2 := removeOneCard (ha x hx)
    have h3 := ih (S:=without S x) (A:=without A x)
      (fun _ ht => ⟨ha _ ht.1,ht.2⟩) (by omega)
      (fun y hy => Nat.le_trans (CycleBound.degreeMono (fun _ h => h.1) (fun _ h _ => h) y)
        (hd y hy.1))
    rw [eraseCount G S x,Nat.succ_mul,show card S - (i+1) = card (without S x) - i by omega]
    have := hd x hx
    omega

/-- The saturation construction of EvenForest.Bounds.saturate works
without a connectivity hypothesis when none is required in the conclusion. -/
theorem saturateCycle {k : Nat} (hf : circBelow G S k) :
    ∃ H, subgraph G H ∧ circBelow H S k ∧
      ∀ x y, S x → S y → x ≠ y → ¬ adj H x y →
        ∃ P, pathOn H S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ k ≤ P.length := by
  let p := fun m => ∃ H, subgraph G H ∧ circBelow H S k ∧ size H = m
  obtain ⟨_,⟨H,hsub,hcirc,rfl⟩,hmax⟩ := attain p (size (complete n)) ⟨_,G,fun _ h => h,hf,rfl⟩
    (by
      rintro _ ⟨R,_,_,rfl⟩
      exact lenSubset (edgeListNodup R) (fun e _ => (memEdges e).mpr trivial))
  refine ⟨H,hsub,hcirc,?_⟩
  intro x y _ _ hxy hno
  obtain ⟨e,he⟩ := pairExists hxy
  have he' : e ∈ edgeBetween x y := by simp [he]
  have hne : ¬ H e := fun h => hno ⟨e,he',h⟩
  let R : Graph n := fun f => H f ∨ f = e
  have hs : size H < size R := by
    apply lenSubset (l := e::edges H) (List.nodup_cons.mpr
      ⟨fun h => hne ((memEdges e).mp h),edgeListNodup H⟩)
    intro f h
    exact (memEdges f).mpr ((List.mem_cons.mp h).symm.imp_left (memEdges f).mp)
  obtain ⟨W,hw,hw'⟩ : ∃ W, cycleOn R S W ∧ k ≤ W.length := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_gt hs (hmax _ ⟨R,fun f h => Or.inl (hsub f h),
      fun W hw => Nat.lt_of_not_ge (fun h' => h ⟨W,hw,h'⟩),rfl⟩)
  have hew : cycleGraph W e := by
    apply Classical.byContradiction
    intro h
    apply Nat.not_lt_of_ge hw' (hcirc W ⟨hw.1,hw.2.1,hw.2.2.1,?_⟩)
    exact fun f hf => (hw.2.2.2 f hf).resolve_right (fun h' => h (h' ▸ hf))
  have hwa : cycleOn R (allV n) W := ⟨hw.1,hw.2.1,fun _ _ => trivial,hw.2.2.2⟩
  obtain ⟨P,a,b,hp,hperm,h₁,h₂,hab⟩ := openAtEdge hwa hew
  have hl := hperm.length_eq
  have hnot := endNotAdjacent hp.2.1 (hl ▸ hw.1) h₁ h₂ hab
  have hp' : pathOn H S P := by
    refine ⟨hp.1,hp.2.1,fun z hz => hw.2.2.1 _ (hperm.mem_iff.mpr hz),?_⟩
    exact fun f hf => (hp.2.2.2 f hf).resolve_right (fun h' => hnot (h' ▸ hf))
  have hv := pairVertices he'
  have hv' := pairVertices hab
  have horder : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by grind
  rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨P,hp',h₁,h₂,by omega⟩
  exact ⟨P.reverse,⟨by simpa using hp'.1,(List.reverse_perm _).symm.nodup hp.2.1,
    fun _ h => hp'.2.2.1 _ (List.mem_reverse.mp h),linkReverse hp'.2.2.2 hp'.2.1⟩,
    by rw [List.head?_reverse,h₂],by rw [List.getLast?_reverse,h₁],
    by rw [List.length_reverse];omega⟩


theorem closureDegree (hm : 3 ≤ card S) (hc : circBelow G S (card S)) :
    ∃ H, subgraph G H ∧ circBelow H S (card S) ∧
      ∀ x y, S x → S y → x ≠ y → ¬adj H x y →
      degreeIn H S x + degreeIn H S y < card S := by
  obtain ⟨H,hg,hh,hs⟩ := saturateCycle hc
  refine ⟨H,hg,hh,?_⟩
  intro x y hx hy hxy hn
  obtain ⟨P,hp,hl,hr,ht⟩ := hs x y hx hy hxy hn
  have hv := CycleBound.spans hp.2.2.1 hp.2.1 ht
  have he := cardList hp.2.1
  rw [hv] at he
  have hd := Nat.add_le_add (kpDegree H P x) (kpDegree H P y)
  rw [hv] at hd
  apply Nat.lt_of_not_ge
  intro hf
  obtain ⟨Q,hq,hQ⟩ := CycleBound.closeHits hp hl hr (by omega) (by omega)
  have := hh Q hq
  omega

theorem maxMissing (hm : 3 ≤ card S) (hc : circBelow G S (card S)) :
    ∃ x y, S x ∧ S y ∧ x ≠ y ∧ ¬adj G x y ∧ degreeIn G S y ≤ degreeIn G S x ∧
      ∀ a b, S a → S b → a ≠ b → ¬adj G a b →
        degreeIn G S a + degreeIn G S b ≤ degreeIn G S x + degreeIn G S y := by
  let p (k : Nat) := ∃ x y, S x ∧ S y ∧ x ≠ y ∧ ¬adj G x y ∧
      degreeIn G S y ≤ degreeIn G S x ∧ degreeIn G S x + degreeIn G S y = k
  have fill (a b : Fin n) (ha : S a) (hb : S b) (hne : a ≠ b) (hn : ¬adj G a b) :
      p (degreeIn G S a + degreeIn G S b) := by
    rcases Nat.le_total (degreeIn G S b) (degreeIn G S a) with h|h
    · exact ⟨a,b,ha,hb,hne,hn,h,rfl⟩
    exact ⟨b,a,hb,ha,hne.symm,fun h => hn (adjSym h),h,Nat.add_comm _ _⟩
  have hex : ∃ k, p k := by
    apply Classical.byContradiction
    intro h
    obtain ⟨P,hp,hl⟩ := ore (G:=G) hm fun a b ha hb hn hn' =>
      False.elim (h ⟨_,fill a b ha hb hn hn'⟩)
    have := hc P hp
    omega
  obtain ⟨_,⟨x,y,hx,hy,hn,hn',ho,rfl⟩,hmax⟩ := attain p (card S + card S) hex
    (by rintro _ ⟨a,b,_,_,_,_,_,rfl⟩
        exact Nat.add_le_add (degreeCap G S a) (degreeCap G S b))
  exact ⟨x,y,hx,hy,hn,hn',ho,fun _ _ ha hb hne hno => hmax _ (fill _ _ ha hb hne hno)⟩

theorem deficitClass (hm : 3 ≤ card S) (hc : circBelow G S (card S)) :
    ∃ H x y, subgraph G H ∧ S x ∧ S y ∧ x ≠ y ∧ ¬adj H x y ∧
      degreeIn H S y ≤ degreeIn H S x ∧ degreeIn H S x + degreeIn H S y < card S ∧
      countIn H S ≤ chooseTwo (card S - degreeIn H S y) + degreeIn H S y * degreeIn H S y := by
  obtain ⟨H,hg,hh,hd⟩ := closureDegree hm hc
  obtain ⟨x,y,hx,hy,hn,hn',ho,hmax⟩ := maxMissing hm hh
  have hsum := hd _ _ hx hy hn hn'
  refine ⟨H,x,y,hg,hx,hy,hn,hn',ho,hsum,?_⟩
  let A := fun z => S z ∧ z ≠ x ∧ ¬adj H x z
  have hA : card (without S x) = degreeIn H S x + card A := by
    apply partCardSplit (S:=neighbors (induced H S) x)
    · exact fun z hz ht => ht.2.2 (indAdj.mp hz).1
    intro z
    constructor
    · rintro ⟨hz,hne⟩
      by_cases h : adj H x z
      · exact .inl (indAdj.mpr ⟨h,hx,hz⟩)
      exact .inr ⟨hz,hne,h⟩
    · rintro (h|h)
      · exact ⟨(indAdj.mp h).2.2,(adjNe h).symm⟩
      exact ⟨h.1,h.2.1⟩
  have := removeOneCard hx
  refine countRemoveLow (A:=A) (fun _ h => h.1) (by omega) ?_
  exact fun z hz => Nat.le_of_add_le_add_left (hmax _ _ hx hz.1 hz.2.1.symm hz.2.2)


theorem cone_degree (G : Graph n) (hx : S x) :
    degreeIn G S x + 1 ≤ degreeIn (cone G) (coneSet S) x.castSucc := by
  refine Nat.le_trans (sixConeDegree (induced G S) x) (cardMono ?_)
  rintro z ⟨e,he,h⟩
  have hh := pairVertices he
  refine ⟨e,he,?_⟩
  rcases h with h|⟨u,v,hu,hv,ha⟩
  · have hs : coneSet S x.castSucc := coneSetCast.mpr hx
    have ht : coneSet S (Fin.last n) := .inl rfl
    have := coneNotLast x
    exact ⟨.inl h, by unfold endsIn; unfold incident at h; grind⟩
  obtain ⟨h1,h2,h3⟩ := indAdj.mp ha
  exact ⟨.inr ⟨u,v,hu,hv,h1⟩,by
    unfold endsIn
    rw [hu,hv]
    exact ⟨coneSetCast.mpr h2,coneSetCast.mpr h3⟩⟩

/-- A form of the Chvátal obstruction retaining both the degree price
and the edge bound. The vertex x is a genuine vertex of the graph. -/
theorem pathIndex (hm : 2 ≤ card S) (hn : ¬hasPath G S (card S)) :
    ∃ i x, S x ∧ 1 ≤ i ∧ 2*i ≤ card S ∧ degreeIn G S x + 1 ≤ i ∧
      countIn G S ≤ chooseTwo (card S - i) + i*(i-1) := by
  have hc : circBelow (cone G) (coneSet S) (card (coneSet S)) := by
    have hn' : ¬hasPath G S (card S - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    rw [coneSetCard,show card S + 1 = card S - 1 + 2 by omega]
    exact coneSetCirc hn'
  have h3 : 3 ≤ card (coneSet S) := by rw [coneSetCard]; omega
  obtain ⟨H,a,b,hg,ha,hb,hab,hno,ho,hs,he⟩ := deficitClass h3 hc
  have hnlast : b ≠ Fin.last n := by
    intro h
    subst b
    obtain ⟨v,rfl⟩ := conePullVertex hab
    obtain ⟨e,hh,hg'⟩ := sixConeAdj G v
    exact hno ⟨e,hh,hg e hg'⟩
  obtain ⟨x,rfl⟩ := conePullVertex hnlast
  have hx := coneSetCast.mp hb
  let i := degreeIn H (coneSet S) x.castSucc
  have hi : degreeIn G S x + 1 ≤ i :=
    Nat.le_trans (cone_degree G hx)
      (CycleBound.degreeMono (fun _ h => h) (fun e h _ => hg e h) _)
  have ht : 2*i ≤ card S := by
    rw [coneSetCard] at hs
    unfold i
    omega
  refine ⟨i,x,hx,by omega,ht,hi,?_⟩
  have hcap : countIn G S + card S ≤ countIn H (coneSet S) :=
    Nat.le_trans (coneSetCount G S) (CycleBound.monoSize fun e he => ⟨hg e he.1,he.2⟩)
  change countIn H (coneSet S) ≤ chooseTwo (card (coneSet S) - i) + i*i at he
  rw [coneSetCard,show card S + 1 - i = (card S - i) + 1 by omega,nextChoose] at he
  have hmul : i*(i-1) + i = i*i := by
    conv => rhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ i by omega)]
    rw [Nat.mul_add,Nat.mul_one]
  omega

end
end MixedForest
