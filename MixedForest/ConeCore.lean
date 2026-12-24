import MixedForest.CycleMerge

/-!
# Projecting the Kopylov core

We use the saturation and disintegration theorems formalized in
EvenForest.Bounds. Projection keeps the missing pairs of the *original*
core, and gives a low-degree vertex if the full component was larger.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {H₁ : Graph (n+1)} {p j : Nat} {B : VSet n}

theorem coneUp (hg : subgraph (cone G) H₁) (ha : adj G x y) :
    adj H₁ x.castSucc y.castSucc := by
  obtain ⟨e,he⟩ := getEdge (show x.castSucc ≠ y.castSucc from
    fun h => adjNe ha (Fin.castSucc_inj.mp h))
  refine ⟨e,he,hg e (.inr ?_)⟩
  rcases pairVertices he with h|h
  · exact ⟨x,y,h.1,h.2,ha⟩
  · exact ⟨y,x,h.1,h.2,adjSym ha⟩

theorem coneApex {x : Fin (n+1)}
    (hg : subgraph (cone G) H₁) (hx : x ≠ Fin.last n) :
    adj H₁ x (Fin.last n) := by
  obtain ⟨e,he⟩ := getEdge hx
  refine ⟨e,he,hg e (.inl ?_)⟩
  unfold incident
  rcases pairVertices he with h|h <;> grind

theorem coneDegree (hg : subgraph (cone G) H₁) (hx : S x) :
    degreeIn G S x + 1 ≤ degreeIn H₁ (coneSet S) x.castSucc := by
  let Y := neighbors (induced G S) x
  have hd : (Fin.last n :: (vertices Y).map Fin.castSucc).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,mappedDistinct (distinctVertices Y)
      (fun _ _ _ _ h => Fin.castSucc_inj.mp h)⟩
    simp [coneNotLast]
  have hh := lenSubset (r:=vertices (neighbors (induced H₁ (coneSet S)) x.castSucc)) hd
    (by
      intro i hi
      apply vertexMem.mpr
      rcases List.mem_cons.mp hi with rfl|hi
      · exact indAdj.mpr ⟨coneApex hg (coneNotLast _),coneSetCast.mpr hx,.inl rfl⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
      obtain ⟨ha,hx,hy⟩ := indAdj.mp (vertexMem.mp hy)
      exact indAdj.mpr ⟨coneUp hg ha,coneSetCast.mpr hx,coneSetCast.mpr hy⟩)
  rw [List.length_cons,List.length_map] at hh
  exact hh

theorem coneApexDegree (hg : subgraph (cone G) H₁) (S : VSet n) :
    card S ≤ degreeIn H₁ (coneSet S) (Fin.last n) := by
  have hd := mappedDistinct (distinctVertices S)
    (f:=Fin.castSucc) (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
  have hh := lenSubset (r:=vertices (neighbors (induced H₁ (coneSet S)) (Fin.last n))) hd
    (by
      intro i hi
      apply vertexMem.mpr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
      exact indAdj.mpr ⟨adjSym (coneApex hg (coneNotLast _)),.inl rfl,
        coneSetCast.mpr (vertexMem.mp hy)⟩)
  rw [List.length_map] at hh
  exact hh

theorem coneMono (ht : inside T S) : inside (coneSet T) (coneSet S) := by
  rintro v (h|⟨z,hz,h⟩)
  · exact .inl h
  exact .inr ⟨z,ht z hz,h⟩

theorem coneMaximal {A : VSet (n+1)} (hg : subgraph (cone G) H₁)
    (ha : inside A (coneSet S)) (hc : clique H₁ A)
    (hm : ∀ W, inside W (coneSet S) → clique H₁ W → card W ≤ card A) :
    A (Fin.last n) := by
  apply Classical.byContradiction
  intro hn
  let U : VSet (n+1) := fun x => A x ∨ x = Fin.last n
  have hs : inside U (coneSet S) := fun x h => h.elim (ha x) Or.inl
  have ht : clique H₁ U := by
    intro e he
    rcases he with ⟨h1|h1,h2|h2⟩
    · exact hc e ⟨h1,h2⟩
    · exact hg _ (.inl (.inr h2.symm))
    · exact hg _ (.inl (.inl h1.symm))
    · exact hg _ (.inl (.inl h1.symm))
  exact Nat.not_lt_of_ge (hm _ hs ht) (cardStrict (fun _ h => .inl h) (.inr rfl) hn)



def peels (G : Graph n) (S B : VSet n) (j : Nat) : Prop :=
  ∀ U, inside B U → inside U S → card B < card U →
    ∃ x, U x ∧ ¬B x ∧ degreeIn G U x ≤ j

theorem peelCount (hi : inside B S) (hp : peels G S B j) :
    countIn G S ≤ countIn G B + j*(card S-card B) := by
  generalize hd : card S = v
  induction v using Nat.strongRecOn generalizing S with
  | ind v ih =>
    by_cases hs : card B < card S
    · obtain ⟨x,hx,hb,hj⟩ := hp S hi (fun _ h => h) hs
      have hh := removeOneCard hx
      have hu : inside B (without S x) :=
        fun z hz => ⟨hi z hz,fun h => hb (h ▸ hz)⟩
      have hle := ih _ (by change card (without S x) < v;omega) hu
        (fun T t1 t2 => hp T t1 (fun i h => (t2 i h).1)) rfl
      rw [eraseCount G S x,show v-card B=card (without S x)-card B+1 by omega,
        Nat.mul_succ]
      omega
    have he : B = S := by
      funext z
      exact propext ⟨hi z,fun h => Classical.byContradiction fun hn =>
        hs (cardStrict hi h hn)⟩
    subst B
    omega

theorem sparsePeelBound (hh : j ≤ card S)
    (hp : ∀ U, inside U S → j < card U → ∃ x, U x ∧ degreeIn G U x ≤ j) :
    countIn G S ≤ splitValue (card S) j := by
  generalize he : card S = v
  induction v using Nat.strongRecOn generalizing S with
  | ind v ih =>
    by_cases hs : j < card S
    · obtain ⟨x,hx,hj⟩ := hp S (fun _ h => h) hs
      have hd := removeOneCard hx
      have hle := ih (card (without S x)) (by omega) (S:=without S x) (by omega)
        (fun U hu => hp U (fun i h => (hu i h).1)) rfl
      have ht := splitStep hs
      rw [show card S - 1 = card (without S x) by omega] at ht
      rw [eraseCount G S x,← he]
      omega
    have hj : card S = j := by omega
    have hc := countCap G S
    have ht := splitExact (b:=j) (n:=j) (Nat.le_refl _)
    have hq := twiceChoose j
    have hm := nextChoose j
    rw [hj] at hc
    rw [← he,hj]
    omega

/-- A projected cone bound for every connected path-free component. -/
theorem componentCore (hc : connected G S) (hp : 4 ≤ p)
    (hn : p+1 ≤ card S) (hno : ¬hasPath G S (p+1)) :
    countIn G S ≤ splitValue (card S) ((p-1)/2) ∨
    ∃ B j, inside B S ∧ 1 ≤ j ∧ j ≤ (p-1)/2 ∧ card B + j = p ∧ peels G S B j := by
  obtain ⟨H,hg,hconn,hf,hs⟩ := saturate (coneSetTwo hc (by omega)) (coneSetCirc hno)
  rcases kopylovCore (by omega) hconn hf hs with h|⟨A,ha,hcl,hsize,hmax⟩
  · left
    apply sparsePeelBound (by omega)
    intro U hu ht
    obtain ⟨z,hz,hd⟩ := h (coneSet U) (coneMono hu) (by rw [coneSetCard];omega)
    rcases hz with rfl | ⟨x,hx,rfl⟩
    · have := coneApexDegree hg U
      by_cases hh : card U = (p+2-1)/2
      · obtain ⟨x,hx⟩ := cardPos (S:=U) (by omega)
        have hle : degreeIn G U x ≤ card (without U x) :=
          cardMono (S:=neighbors (induced G U) x)
            (fun i ha => ⟨(indAdj.mp ha).2.2,(adjNe ha).symm⟩)
        have := removeOneCard hx
        exact ⟨x,hx,by omega⟩
      omega
    exact ⟨x,hx,by have := coneDegree hg hx;omega⟩
  have ha' := coneMaximal hg ha hcl hmax
  let B : VSet n := fun i => A i.castSucc
  have hb : inside B S := fun z h => coneSetCast.mp (ha _ h)
  have hlen : card B + 1 = card A := conePullCard A ha'
  have hmax' := saturatedCliqueBound (by omega) (by rw [coneSetCard];omega) hconn hf ha hcl
  let j := p - card B
  right
  refine ⟨B,j,hb,by unfold j;omega,by unfold j;omega,by unfold j;omega,?_⟩
  intro U hu ht hlt
  have hsub : inside A (coneSet U) := by
    intro i hi
    by_cases he : i = Fin.last n
    · exact .inl he
    obtain ⟨z,rfl⟩ := conePullVertex he
    exact coneSetCast.mpr (hu _ hi)
  obtain ⟨i,hi,hn',hi'⟩ := kopylovPeel (by omega) hconn hf hs ha hcl hmax
    hsub (coneMono ht) (by rw [coneSetCard];omega)
  rcases hi with rfl|⟨x,hx,rfl⟩
  · exact (hn' ha').elim
  refine ⟨x,hx,hn',?_⟩
  have := coneDegree hg hx
  unfold j
  omega


theorem costDegree (hd : ∀ x, S x → k ≤ degreeIn G S x) :
    k * card S ≤ 2 * countIn G S := by
  have h := atLeast (R:=induced G S) (B:=S) (k:=k) hd
  have he : countIn (induced G S) S = countIn G S := by
    unfold countIn
    rw [inducedSame (G:=induced G S) (S:=S) (fun _ h => h.2)]
  rw [he] at h
  change countIn G S + countIn G S ≥ _ at h
  omega

theorem getCheap (h : 2*countIn G S < k * card S) :
    ∃ x, S x ∧ degreeIn G S x < k := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le_of_lt h (costDegree fun x hx => Nat.le_of_not_gt fun ht => hn ⟨x,hx,ht⟩)

theorem componentSplit (hc : component G S B) :
    countIn G S = countIn G B + countIn G (diffV S B) ∧
      card S = card B + card (diffV S B) := by
  refine ⟨?_,(cardSubtract hc.1).symm⟩
  apply splitSize
  · intro e
    constructor
    · intro h
      have ha := edgeAdj h.1
      by_cases h1 : B e.val.1
      · exact Or.inl ⟨h.1,h1,hc.2.2 _ _ h1 h.2.2 ha⟩
      exact Or.inr ⟨h.1,⟨h.2.1,h1⟩,h.2.2,fun h2 => h1 (hc.2.2 _ _ h2 h.2.1 (adjSym ha))⟩
    rintro (h|h)
    · exact ⟨h.1,hc.1 _ h.2.1,hc.1 _ h.2.2⟩
    exact ⟨h.1,h.2.1.1,h.2.2.1⟩
  exact fun _ h h' => h'.2.1.2 h.2.1

theorem restrictDegree (ht : inside T S) (hb : sealedSet G S T) (hx : T x) :
    degreeIn G S x = degreeIn G T x := by
  apply congrArg card
  funext y
  apply propext
  simp only [neighbors,indAdj,hx,ht x hx,true_and]
  exact ⟨fun h => ⟨h.1,hb x y hx (ht x hx) h.2 h.1⟩,fun h => ⟨h.1,ht _ h.2⟩⟩

theorem compClosed (hc : component G S B) : sealedSet G S B :=
  fun _ _ h _ => hc.2.2 _ _ h

theorem diffClosed (hc : component G S B) : sealedSet G S (diffV S B) :=
  fun _ _ h _ hy ha => ⟨hy,fun h' => h.2 (hc.2.2 _ _ h' h.1 (adjSym ha))⟩

theorem cycleMax (hk : 2 ≤ k) (hs : 0 < card S)
    (he : k*card S < 2*countIn G S + k) :
    ∃ P, longestCycle G S P ∧ k < P.length := by
  have hw : ∃ P, cycleOn G S P ∧ k < P.length := by
    apply Classical.byContradiction
    intro hf
    exact Nat.not_le_of_lt he (egCycleBound hk hs fun P hp =>
      Nat.le_of_not_gt fun h => hf ⟨P,hp,h⟩)
  obtain ⟨P,hp,hl⟩ := hw
  let A (i : Nat) := ∃ P, cycleOn G S P ∧ P.length = i
  have hb : ∀ i, A i → i ≤ card S := by
    rintro _ ⟨Q,hq,rfl⟩
    rw [←cardList hq.2.1]
    exact cardMono hq.2.2.1
  obtain ⟨i,⟨Q,hq,rfl⟩,ht⟩ := attain A _ ⟨_,P,hp,rfl⟩ hb
  exact ⟨Q,⟨hq,fun R hr => ht _ ⟨R,hr,rfl⟩⟩,Nat.lt_of_lt_of_le hl (ht _ ⟨P,hp,rfl⟩)⟩

theorem cycleComponent {P : WalkList n} (hp : cycleOn G S P) :
    ∃ B, component G S B ∧ inside (verts P) B ∧ P.length ≤ card B := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (show P ≠ [] by
    have := hp.1
    intro h
    simp [h] at this)
  obtain ⟨B,hc,hb⟩ := componentAt G (hp.2.2.1 x hx)
  have ha := contain hc (cycleVertexTwoConnected (allCycle hp)).2.1 hp.2.2.1 hx hb
  exact ⟨B,hc,ha,by rw [←cardList hp.2.1];exact cardMono ha⟩

end
end MixedForest
