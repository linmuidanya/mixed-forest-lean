import MixedForest.OddConnected

/-! # Crossing colors and path joins in an internal representative -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

/- These forms of the partition and path arguments in EvenForest.PathBase
apply without the trial hypotheses for an even path. -/
variable {𝒯 : Parts n} {P Q : WalkList n} {d : Nat}

theorem partCross (hi : internalRep c 𝒯 G) (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    (hne : S ≠ T) (hx : S x) (hy : T y) :
    ∃ H, rep c H ∧ subgraph G H ∧ adj H x y := by
  have hdis := hi.1.2.2.2 S hS T hT hne
  obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (fun h => hdis x hx (h.symm ▸ hy))
  have hm : e ∈ edgeBetween x y := by simp [he]
  have hc : crossing 𝒯 e := by
    rintro ⟨A,hA,h1,h2⟩
    have hax : A x ∧ A y := by have := pairVertices hm;grind
    by_cases h : A = S
    · subst A
      exact hdis y hax.2 hy
    exact hi.1.2.2.2 A hA S hS h x hax.1 hx
  obtain ⟨R,hr,hg⟩ := extendRainbow hi.2.1
  refine ⟨swapIn c R e,exchange hr e,?_,e,hm,.inl rfl⟩
  intro f hf
  refine Or.inr ⟨hg f hf,?_⟩
  intro heq
  exact (hi.2.2.2.1 f hf).2 ((memColors _).mpr ⟨e,hc,heq.symm⟩)

theorem freshJoin (hi : internalRep c 𝒯 G) (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    (hne : S ≠ T) (hP : pathOn G S P) (hQ : pathOn G T Q) :
    ∃ R, rep c R ∧ subgraph G R ∧ pathOn R (allV n) (P++Q) := by
  obtain ⟨R,hr,hg,ha⟩ := partCross hi hS hT hne
    (hP.2.2.1 _ (List.getLast_mem hP.1)) (hQ.2.2.1 _ (List.head_mem hQ.1))
  refine ⟨R,hr,hg,by simp [hP.1],List.nodup_append.mpr ⟨hP.2.1,hQ.2.1,?_⟩,fun _ _ => trivial,?_⟩
  · rintro i hi' j hj rfl
    exact hi.1.2.2.2 S hS T hT hne i (hP.2.2.1 i hi') (hQ.2.2.1 i hj)
  exact linkJoin (pathLift hP hg).2.2.2 (pathLift hQ hg).2.2.2
    (List.getLast?_eq_some_getLast hP.1) (List.head?_eq_some_head hQ.1) ha

theorem partsLeft (hi : internalRep c 𝒯 G) (hS : S ∈ 𝒯)
    (hf : crossCount c 𝒯 + 1 ≤ 𝒯.length)
    (hb : ∀ B ∈ 𝒯, B ≠ S → 2*(countIn G B + 1) ≤ d * card B) :
    2 * UsesColors c ≤ 2 * countIn G S + d * (n - card S) := by
  have ht := hi.1
  have hU : ∀ x, outside S x ↔ ∃ B ∈ 𝒯.erase S, B x := by
    intro x
    constructor
    · intro hx
      obtain ⟨B,hs,hx'⟩ := ht.2.2.1 x
      exact ⟨B,ht.1.mem_erase_iff.mpr ⟨by intro h;subst B;exact hx hx',hs⟩,hx'⟩
    rintro ⟨B,hs,hx⟩
    obtain ⟨hne,h⟩ := ht.1.mem_erase_iff.mp hs
    exact ht.2.2.2 B h S hS hne _ hx
  have hl := pathPartitionSum hi (ht.1.erase S) (fun _ h => List.mem_of_mem_erase h)
    hU (d := d) (fun B h => hb B (List.mem_of_mem_erase h) (ht.1.mem_erase_iff.mp h).1)
  rw [List.length_erase_of_mem hS,show card (outside S) = n-card S by
    have := cardOutside S;omega] at hl
  have he := pathPartSplit (U := allV n) (V := outside S) hi hS
    (fun _ h h' => h' h) (by intro x;exact iff_of_true trivial (Classical.em _))
  rw [countAllEdges] at he
  have := internalCount hi
  omega

theorem partsLong (_hn : 0 < n) (hd : 2 ≤ d) (hi : internalRep c 𝒯 G)
    (hf : crossCount c 𝒯 ≤ 𝒯.length) (hk : d*n < 2*UsesColors c) :
    ∃ S ∈ 𝒯, hasPath G S (d+1) := by
  apply Classical.byContradiction
  intro hno
  have he := pathPartitionSum hi (U := allV n) (d := d)
    hi.1.1 (fun _ h => h)
    (fun x => iff_of_true trivial (hi.1.2.2.1 x)) (by
      intro B hB
      refine pathPartEG hd (hi.2.2.1 _ hB) ?_
      intro Q hQ
      exact Nat.le_of_not_gt (fun h => hno ⟨B,hB,pathLengthDown hQ (by omega) h⟩))
  rw [countAllEdges,cardAll] at he
  have := internalCount hi
  omega

theorem partsLongest (hn : 0 < n) (hi : internalRep c 𝒯 G) :
    ∃ l S, S ∈ 𝒯 ∧ hasPath G S l ∧ ∀ B ∈ 𝒯, ∀ Q, pathOn G B Q → Q.length ≤ l := by
  have hex : ∃ k S, S ∈ 𝒯 ∧ hasPath G S k := by
    obtain ⟨S,hs,hx⟩ := hi.1.2.2.1 ⟨0,hn⟩
    exact ⟨1,S,hs,[_],pathSingleton G hx,rfl⟩
  obtain ⟨l,⟨A,hA,hp⟩,hmax⟩ := attain (fun k => ∃ S, S ∈ 𝒯 ∧ hasPath G S k) n hex (by
    rintro _ ⟨_,_,q,hq,rfl⟩;rw [← cardList hq.2.1];exact cardLe _)
  exact ⟨l,A,hA,hp,fun B hB q hq => hmax _ ⟨B,hB,q,hq,rfl⟩⟩

end
end MixedForest
