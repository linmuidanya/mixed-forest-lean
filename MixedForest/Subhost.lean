import MixedForest.Prescribe

/-!
# Induction on a complete subhost
We transport a coloring along an arbitrary injection, including the actual list
of colors on every edge of every path. This is needed when an induction copy
may use edges outside our current representative.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound

def pullColor (c : Coloring n) (f : Fin m → Fin n) : Coloring m :=
  fun e => col c (f e.val.1) (f e.val.2)

def InCopy (c : Coloring n) (S : VSet n) (F : List Nat) : Prop :=
  ∃ ps : List (WalkList n), IsCopy F ps ∧ ((ps.flatMap pathEdges).map c).Nodup ∧
    inside (verts ps.flatten) S

theorem InCopy.of_all (h : HasRainbowCopy c F) : InCopy c (allV n) F := by
  obtain ⟨ps,hp,hc⟩ := h
  exact ⟨ps,hp,hc,fun _ _ => trivial⟩

theorem InCopy.forget (h : InCopy c S F) : HasRainbowCopy c F := by
  obtain ⟨ps,hp,hc,_⟩ := h
  exact ⟨ps,hp,hc⟩

theorem pullBetween (c : Coloring n) (f : Fin m → Fin n)
    (hi : ∀ x y, f x = f y → x = y) (a b : Fin m) :
    (edgeBetween (f a) (f b)).map c = (edgeBetween a b).map (pullColor c f) := by
  by_cases h : a = b
  · subst b; simp [edgeBetween]
  obtain ⟨e,he⟩ := pairExists h
  obtain ⟨g,hg⟩ := pairExists (show f a ≠ f b from fun he => h (hi a b he))
  have hc := eqCol c (show g ∈ edgeBetween (f a) (f b) by simp [hg])
  rw [he,hg]
  rcases pairVertices (show e ∈ edgeBetween a b by simp [he]) with h|h
  · simp [pullColor,h.1,h.2,hc]
  simp [pullColor,h.1,h.2,hc,colSym c (f b) (f a)]

theorem pullPath (c : Coloring n) (f : Fin m → Fin n)
    (hi : ∀ x y, f x = f y → x = y) (P : WalkList m) :
    (pathEdges (P.map f)).map c = (pathEdges P).map (pullColor c f) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    cases P with
    | nil => rfl
    | cons y Q =>
      simp only [List.map_cons,pathEdges,List.map_append,pullBetween c f hi] at ih ⊢
      rw [ih]

theorem pullCopy {f : Fin m → Fin n} (hi : ∀ x y, f x = f y → x = y)
    (hs : ∀ x, S (f x)) (hp : HasRainbowCopy (pullColor c f) F) :
    InCopy c S F := by
  obtain ⟨ps,⟨hl,hn⟩,hr⟩ := hp
  refine ⟨ps.map (List.map f),⟨?_,?_⟩,?_,?_⟩
  · simpa [List.map_map,Function.comp_def] using hl
  · rw [← List.map_flatten]
    exact mappedDistinct hn (fun x _ y _ => hi x y)
  · rw [List.flatMap_map,List.map_flatMap]
    rw [List.map_flatMap] at hr
    simp only [pullPath c f hi]
    exact hr
  · rw [← List.map_flatten]
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact hs x

/-- Surjectivity onto S is enough for the lower estimate on the palette. -/
theorem pullPalette (c : Coloring n) {f : Fin m → Fin n}
    (ho : ∀ x, S x → ∃ a, f a = x) :
    palette c S ≤ UsesColors (pullColor c f) := by
  rw [←paletteSize]
  apply lenSubset (distinctErase _)
  intro i hi
  obtain ⟨e,he,rfl⟩ := (memColors _).mp hi
  obtain ⟨a,ha⟩ := ho _ he.1
  obtain ⟨b,hb⟩ := ho _ he.2
  have hne : a ≠ b := by
    intro h
    have hx := ha.symm.trans ((congrArg f h).trans hb)
    have := e.property
    omega
  obtain ⟨g,hg⟩ := getEdge hne
  have hcol : c e = col c e.val.1 e.val.2 := by simp [col,edgeBetween,e.property]
  refine (memColors _).mpr ⟨g,trivial,?_⟩
  rcases pairVertices hg with h|h
  · simp only [pullColor,h.1,h.2,ha,hb,hcol]
  simp only [pullColor,h.1,h.2,hb,ha,hcol,colSym c e.val.2 e.val.1]

theorem paletteCopy (ht : antiRamsey (card S) F < palette c S) : InCopy c S F := by
  let f : Fin (card S) → Fin n := (vertices S).get
  have hi : ∀ x y, f x = f y → x = y :=
    fun _ _ h => Fin.ext ((distinctVertices S).getElem_inj.mp h)
  have hs : ∀ x, S (f x) := fun x => vertexMem.mp (List.get_mem _ x)
  have ho : ∀ x, S x → ∃ a, f a = x :=
    fun _ hx => List.mem_iff_get.mp (vertexMem.mpr hx)
  have h := pullPalette c ho
  apply pullCopy hi hs
  exact Classical.byContradiction fun hn =>
    Nat.not_lt_of_ge (Nat.le_trans h (arWitness hn)) ht

theorem countCopy (hr : rainbow c R) (ht : antiRamsey (card S) F < countIn R S) :
    InCopy c S F := paletteCopy (Nat.lt_of_lt_of_le ht (rainbowBound hr S))

theorem pathEdgeLen (P : WalkList n) :
    (pathEdges P).length ≤ P.length - 1 := by
  induction P with
  | nil => simp [pathEdges]
  | cons a P ih =>
    cases P with
    | nil => simp [pathEdges]
    | cons b Q =>
      have h : (edgeBetween a b).length ≤ 1 := by
        unfold edgeBetween
        repeat' split
        all_goals simp
      rw [pathEdges,List.length_append]
      simp only [List.length_cons] at ih ⊢
      omega

theorem copyLength {ps : List (WalkList n)} (hp : IsCopy F ps) :
    card (verts ps.flatten) = F.sum := by
  rw [cardList hp.2,List.length_flatten,hp.1]

theorem forestEdgeLen (ps : List (WalkList n)) :
    (ps.flatMap pathEdges).length ≤ ps.flatten.length := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    rw [List.flatMap_cons,List.flatten_cons,List.length_append,List.length_append]
    have := pathEdgeLen P
    omega

theorem colorLen {ps : List (WalkList n)} (hp : IsCopy F ps) (c : Coloring n) :
    ((ps.flatMap pathEdges).map c).length ≤ F.sum := by
  rw [List.length_map,←hp.1,←List.length_flatten]
  exact forestEdgeLen ps

theorem joinCopy {ps : List (WalkList n)} {P : WalkList n}
    (hp : IsCopy F ps) (hc : ((ps.flatMap pathEdges).map c).Nodup)
    (hr : rainbow c R)
    (hP : pathOn (EvenForest.discard c R ((ps.flatMap pathEdges).map c))
      (outside (verts ps.flatten)) P)
    (hl : P.length = m) :
    HasRainbowCopy c (m :: F) := by
  refine ⟨P::ps,⟨by simp [hp.1,hl],?_⟩,?_⟩
  · rw [List.flatten_cons]
    exact List.nodup_append.mpr ⟨hP.2.1,hp.2,by
      rintro v hv _ hw rfl; exact hP.2.2.1 _ hv hw⟩
  · rw [List.flatMap_cons,List.map_append]
    refine List.nodup_append.mpr ⟨?_,hc,?_⟩
    · have hnod : (pathEdges P).Nodup := by
        simpa using copyDistinct (ps:=[P]) (by simpa using hP.2.1)
      exact mappedDistinct hnod (fun _ he _ hf =>
        repInject hr (hP.2.2.2 _ he).1 (hP.2.2.2 _ hf).1)
    rintro _ h _ hh rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (hP.2.2.2 e he).2 hh

end
end MixedForest
