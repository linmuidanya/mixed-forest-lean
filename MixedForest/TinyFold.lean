import MixedForest.PairResidual

/-! # The two-edge matching and a triple -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q : WalkList n}

theorem packsOnBoth (hp : pathOn G S P) (hq : pathOn G S Q)
    (hd : ∀ v ∈ P, v ∉ Q) (hl : P.length=i) (hr : Q.length=j) :
    Packs G S [i,j] :=
  (pairPaths hp hq (fun _ h h' => hd _ h h') hl hr).mono fun _ h =>
    (List.mem_append.mp h).elim (hp.2.2.1 _) (hq.2.2.1 _)

theorem threeIsolated (hp : pathOn G S P) (hl : P.length=3)
    (h : ¬ Packs G S [3,2]) (hx : S x) (hy : S y)
    (he : adj G x y) (hn : x ∉ P) : y ∈ P :=
  Classical.byContradiction fun hy' =>
    h (packsOnBoth hp (path2 hx hy he) (by simp;grind) hl rfl)

theorem allInside (hd : ∀ x y, S x → S y → adj G x y → A x) :
    countIn G S ≤ countIn G A := by
  apply monoSize
  intro e he
  have ha := edgeAdj he.1
  exact ⟨he.1,hd _ _ he.2.1 he.2.2 ha,hd _ _ he.2.2 he.2.1 (adjSym ha)⟩

theorem pFourEnds (hp : pathOn G S P) (hl : P.length=4)
    (h : ¬ Packs G S [3,2]) : countIn G S ≤ countIn G (verts P) := by
  rcases P with _|⟨a,_|⟨b,_|⟨d,_|⟨e,Q⟩⟩⟩⟩ <;> simp at hl
  subst Q
  have ha := hp.2.2.1 a (by simp [verts])
  have hb := hp.2.2.1 b (by simp [verts])
  have hd := hp.2.2.1 d (by simp [verts])
  have he := hp.2.2.1 e (by simp [verts])
  have h1 : adj G a b := indexAdj hp.2.2.2 hp.2.1 (i:=0) rfl rfl
  have h2 : adj G b d := indexAdj hp.2.2.2 hp.2.1 (i:=1) rfl rfl
  have h3 : adj G d e := indexAdj hp.2.2.2 hp.2.1 (i:=2) rfl rfl
  have hn := hp.2.1
  simp at hn
  apply allInside
  intro x y hx hy ha'
  apply Classical.byContradiction
  intro hnx
  change x ∉ [a,b,d,e] at hnx
  simp at hnx
  have hy' := threeIsolated (path3 ha hb hd h1 h2 (by grind)) rfl h hx hy ha' (by simp;grind)
  simp at hy'
  apply h
  rcases hy' with rfl|rfl|rfl
  · exact packsOnBoth (path3 hx ha hb ha' h1 (by grind)) (path2 hd he h3)
      (by simp;grind) rfl rfl
  · exact packsOnBoth (path3 hx hb ha ha' (adjSym h1) (by grind)) (path2 hd he h3)
      (by simp;grind) rfl rfl
  exact packsOnBoth (path3 hx hd he ha' h3 (by grind)) (path2 ha hb h1)
    (by simp;grind) rfl rfl

/-- A representative on at least six vertices with at least as many
edges as vertices contains the two desired paths, unless all its edges
are concentrated on four vertices. -/
theorem packedOrFour (hm : 6 ≤ card S) (he : card S ≤ countIn G S)
    (h : ¬Packs G S [3,2]) :
    ∃ A, inside A S ∧ card A=4 ∧ 6 ≤ countIn G A := by
  by_cases h4 : hasPath G S 4
  · obtain ⟨P,hp,hl⟩ := h4
    exact ⟨_,hp.2.2.1,(cardList hp.2.1).trans hl,
      Nat.le_trans (Nat.le_trans hm he) (pFourEnds hp hl h)⟩
  obtain ⟨P,hp,hl⟩ := cycleMax (k:=2) (G:=G) (S:=S) (by omega) (by omega) (by omega)
  have h3 := (dcOpen hp.1).1
  have hlen : P.length=3 :=
    by have : P.length < 4 := Nat.lt_of_not_ge fun h => h4 (pathLengthDown h3 (by omega) h)
       omega
  have ha : countIn G S ≤ countIn G (verts P) := by
    apply allInside
    intro x y hx hy hadj
    apply Classical.byContradiction
    intro hnx
    obtain ⟨Q,hq,heq,hhead⟩ := cycleStart (allCycle hp.1) (threeIsolated h3 hlen h hx hy hadj hnx)
    have hQ := pathWiden (exactSupport hq)
      (show inside (verts Q) S from fun _ h' => h3.2.2.1 _ (heq.mem_iff.mpr h'))
    exact h4 ⟨_,pathPrepend hQ hhead hadj hx (fun h' => hnx (heq.mem_iff.mpr h')),
      by simp [← heq.length_eq,hlen]⟩
  have hu := countCap G (verts P)
  rw [cardList h3.2.1,hlen] at hu
  change _ ≤ 3 at hu
  omega


variable {s : Nat}

theorem twoEvenFold (hi : 1 ≤ i) (hj : 1 ≤ j) (he : s=i+j)
    (hn : 2*s+4 ≤ n) (hk : twoTarget s n ≤ UsesColors c) :
    HasRainbowCopy c [2*i+2,2*j] := by
  have hF : IsEvenLinearForest [2*i+2,2*j] := by
    refine ⟨by simp,?_⟩
    intro a h
    simp at h
    omega
  have hu := antiRamsey_even_linear_forest n (s+1) _ hF (by simp;omega) (by omega)
  simp only [matchingValue,show s+1 ≠ 2 by omega,show n ≠ 2*(s+1) by omega,
    ite_false,evenLinear (show 2 ≤ s+1 by omega) (show 2*(s+1) ≤ n by omega),
    K,C,show 2*(s+1)-2=2*s by omega,show s+1-2=s-1 by omega] at hu
  have ht := chooseMonotone (show 2*(s+1)-3 ≤ 2*s by omega)
  apply Classical.byContradiction
  intro hno
  have := arWitness hno
  unfold twoTarget at hk
  split at hu <;> omega

theorem threeAndTwoEdges (hn : 8 ≤ n) (hk : twoTarget 2 n ≤ UsesColors c) :
    HasRainbowCopy c [3,2,2] := by
  have hfold := twoEvenFold (i:=1) (j:=1) (by decide) (by decide) rfl hn hk
  apply Classical.byContradiction
  intro hno
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  have hm := free_card (adjNe hr.pair)
  have hd := twoBlockPrice hr.toReserved (by decide) (by decide) hn (fun _ => by decide) hfold hno
  change UsesColors c ≤ countIn R (free u v)+3 at hd
  have hh : n+1 ≤ UsesColors c := by
    have hl := Nat.le_trans (Nat.le_max_right _ _) hk
    simp [splitValue,chooseTwo] at hl
    omega
  have h : ¬Packs R (free u v) [3,2] :=
    fun h => hno (attachAtReserve hr.full hr.pair h)
  obtain ⟨A,ha,hm',he⟩ := packedOrFour (by omega) (by omega) h
  have hu : chooseTwo (card A)=6 := by rw [hm'];rfl
  exact hno (oneBanFinish hr.full hr.pair (by simp) (by omega) (by simp;omega)
    (by omega) ha (by omega) (by omega))

theorem groupedOneOdd (hi : 1 ≤ i) (hj : 1 ≤ j) (he : s=i+j)
    (hn : 2*s+4 ≤ n) (hk : twoTarget s n ≤ UsesColors c) :
    HasRainbowCopy c [2*i+1,2*j,2] := by
  by_cases ht : s=2
  · have h1 : i=1 := by omega
    have h2 : j=1 := by omega
    subst s i j
    exact threeAndTwoEdges hn hk
  by_cases hl : UsesColors c < pairTarget s n
  · exact groupLate (by omega) hi hj he hn hk hl (twoEvenFold hi hj he hn hk)
  have hs : 1 ≤ s := by omega
  have hR : HasRainbowCopy c [2*s+1,2] := by
    apply Classical.byContradiction
    intro h
    have := arWitness h
    rw [singleEdgeNonspanning hs hn] at this
    have := oddEdgePalette hs hn
    omega
  have hsub := cutPair (U:=[2*i+1,2*j]) (V:=[2]) (List.Perm.refl _)
  rw [show [2*i+1,2*j].sum=2*s+1 by simp;omega] at hsub
  exact rainbowContain hsub hR

end
end MixedForest
