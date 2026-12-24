import MixedForest.Subhost

/-!
# Charging all edges meeting a small vertex cover

A P_(2a+1)-free graph has a vertex of degree below a or an adjacent
pair whose two degrees are below 2a. A one-step rotation of a longest
path proves this form, with no connectivity requirement.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {P : WalkList n} {a : Nat} {A : VSet n}

theorem firstNeighbors (hp : longest G S P) (hh : P.head? = some x) :
    degreeIn G S x ≤ hits (neighbors G x) P := by
  apply lenSubset (distinctVertices (neighbors (induced G S) x))
    (r := P.filter fun v => decide (neighbors G x v))
  intro y hy
  obtain ⟨hadj,_,hY⟩ := indAdj.mp (vertexMem.mp hy)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true hadj⟩
  apply Classical.byContradiction
  intro hno
  have := hp.2 _ (pathPrepend hp.1 hh (adjSym hadj) hY hno)
  simp at this
  omega

theorem firstLow (hp : longest G S P) (hh : P.head? = some x) :
    degreeIn G S x < P.length := by
  have h := firstNeighbors hp hh
  rw [← hitHead hh] at h
  have hl : hits (neighbors G x) P.tail ≤ P.tail.length := List.length_filter_le _ _
  rw [List.length_tail] at hl
  have : 0 < P.length := List.length_pos_iff.mpr hp.1.1
  omega

theorem rotateHead {A B : WalkList n} {i j : Fin n}
    (hp : longest G S (A ++ B)) (hh : (A ++ B).head? = some x)
    (hi : A.getLast? = some i) (hj : B.head? = some j) (ha : adj G x j) :
    longest G S (A.reverse ++ B) ∧ (A.reverse ++ B).head? = some i := by
  have hus : A.head? = some x := by cases A <;> first | exact hh | simp at hi
  have hlink := linkSplit (P:=A) (Q:=B) hp.1.2.2.2
  have hl := linkJoin (linkReverse hlink.1 (List.nodup_append.mp hp.1.2.1).1)
    hlink.2 (by rw [List.getLast?_reverse,hus]) hj ha
  exact ⟨longestPerm hp ((List.reverse_perm A).symm.append_right B) hl,
    by simp [List.head?_append,List.head?_reverse,hi]⟩

theorem endpointNeighbor (hp : longest G S P) (hh : P.head? = some x)
    (hd : P.length ≤ 2 * degreeIn G S x) :
    ∃ y, S y ∧ adj G x y ∧ degreeIn G S y < P.length := by
  let z := P.getLast hp.1.1
  have hl : P.getLast? = some z := List.getLast?_eq_some_getLast hp.1.1
  by_cases ha : adj G x z
  · obtain ⟨Q,hq,hperm,hz⟩ := longestRotate hp hh hl (adjSym ha) (List.mem_of_getLast? hl)
    exact ⟨z,hp.1.2.2.1 _ (List.mem_of_getLast? hl),ha,by
      rw [hperm.length_eq];exact firstLow hq hz⟩
  have ht : hits (neighbors G x) P.dropLast = hits (neighbors G x) P := by
    obtain ⟨Q,hQ⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hQ,hitSnoc,ite_eq_right (show ¬neighbors G x z from ha)]
    simp
  obtain ⟨A,B,i,j,he,hi,hj,h1,h2⟩ := jointIndex (neighbors G x) (neighbors G x) P
    (by rw [hitHead hh,ht];have := firstNeighbors hp hh;omega) hp.1.1
  subst P
  obtain ⟨hq,hhead⟩ := rotateHead hp hh hi hj h2
  refine ⟨i,hq.1.2.2.1 _ (List.mem_of_head? hhead),h1,?_⟩
  simpa using firstLow hq hhead

/-- All edges meeting A can be priced at a−1 per vertex and a more for
each member of A, even when the subgraph on A is not independent. -/
theorem coveredPathCap (ha : 1 ≤ a) (hp : ¬hasPath G S (2*a+1))
    (hi : inside A S) (hc : subgraph (induced G S) (meets A)) :
    countIn G S ≤ (a-1) * card S + a * card A := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing A S with
  | ind t ih =>
    by_cases ht : t = 0
    · have := countCap G S
      rw [he,ht] at this
      have : countIn G S ≤ 0 := by simpa [chooseTwo] using this
      omega
    obtain ⟨z,hz⟩ := cardPos (S:=S) (by omega)
    obtain ⟨P,hP⟩ := getLongest G hz
    let x := P.head hP.1.1
    have hh : P.head? = some x := List.head?_eq_some_head hP.1.1
    have hx := hP.1.2.2.1 x (List.mem_of_head? hh)
    have hl : P.length ≤ 2*a := Nat.le_of_not_gt
      (fun h => hp (pathLengthDown hP.1 (by omega) h))
    have hhx := firstLow hP hh
    obtain ⟨v,hv,hcost⟩ : ∃ v, S v ∧
        degreeIn G S v ≤ a - 1 + (if A v then a else 0) := by
      by_cases hlo : degreeIn G S x < a
      · exact ⟨x,hx,by omega⟩
      by_cases hax : A x
      · exact ⟨x,hx,by rw [ite_eq_left hax];omega⟩
      obtain ⟨y,hy,hxy,hd⟩ := endpointNeighbor hP hh (by omega)
      obtain ⟨e,hed,hg⟩ := hxy
      have hme := hc e ⟨hg,edgeEnds hed hx hy⟩
      have hay : A y := by have := pairVertices hed; unfold meets at hme;grind
      exact ⟨y,hy,by rw [ite_eq_left hay];omega⟩
    have h1 := removeOneCard hv
    have h2 : card (without A v) + (if A v then 1 else 0) = card A := by
      split
      · next h => exact removeOneCard h
      · next h =>
        have hn : without A v = A := by
          funext y; apply propext; unfold without;grind
        rw [hn,Nat.add_zero]
    have h3 : ¬ hasPath G (without S v) (2*a+1) := by
      rintro ⟨Q,hq,hlen⟩
      exact hp ⟨Q,pathWiden hq (fun _ h => h.1),hlen⟩
    have h4 : subgraph (induced G (without S v)) (meets (without A v)) := by
      rintro e ⟨heg,hx,hy⟩
      exact (hc e ⟨heg,hx.1,hy.1⟩).imp (fun h => ⟨h,hx.2⟩) (fun h => ⟨h,hy.2⟩)
    have h5 := ih _ (show card (without S v) < t by omega) h3
      (fun _ h => ⟨hi _ h.1,h.2⟩) h4 rfl
    rw [eraseCount G S v,← he,← h1,Nat.mul_succ,←h2,Nat.mul_add]
    split at hcost <;> rename_i hv' <;> simp [hv'] <;> omega

end
end MixedForest
