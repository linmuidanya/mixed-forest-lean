import MixedForest.ContactMean

/-! # Two donors on an odd path -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}

theorem exactSites (hh : t≤hits X P) (hl : P.length=2*t+1) (_ht : 1≤t)
    (hi : ¬omitSize X P 0) :
    hits X P=t ∧ ∀ j v, P[j]?=some v → (X v ↔ j%2=1) := by
  obtain ⟨a,Q,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (show 0<P.length by omega))
  have ha : ¬X a := fun hx => hi ⟨[],[],a::Q,rfl,rfl,by simp [brackets,hx]⟩
  have hq : spaced X Q := by
    intro i r s h₁ h₂ hr hs
    obtain ⟨U,V,hv,hu,hw⟩ := indexSplit h₁ h₂
    have hn : U≠[] := fun h => by rw [h] at hu;contradiction
    refine hi ⟨a::U,[],V,by simp [hv],rfl,?_,?_⟩
    · intro v he
      rw [List.getLast?_cons,hu] at he
      simp at he; exact he ▸ hr
    intro v he;rw [hw] at he;exact (Option.some.inj he) ▸ hs
  rw [hitCons,ite_eq_right ha] at hh ⊢
  rw [List.length_cons] at hl
  obtain ⟨hu,hx⟩ := spacedBound hq (by
    intro v he hv
    apply hi
    refine ⟨a::Q,[],[],by simp,rfl,?_,by simp⟩
    intro u h
    rw [List.getLast?_cons,he] at h
    change some v=some u at h
    have h' := Option.some.inj h
    exact h' ▸ hv)
  refine ⟨by omega,?_⟩
  rintro (_|j) v hv
  · simp at hv;subst v;simpa using ha
  rw [List.getElem?_cons_succ] at hv
  rw [hx (by omega) j v hv];omega

/-- The partition of the block is determined by the two large rows.
Only odd positions in one-based indexing can be replaced. -/
structure ExchangeSites (G : Graph n) (A : VSet n) (P : WalkList n)
    (U : VSet n) (x y : Fin n) (t : Nat) : Prop where
  track : pathOn G A P
  spans : verts P=A
  length : P.length=2*t+1
  size : card U=t
  inner : inside U A
  offx : ¬A x
  offy : ¬A y
  different : x≠y
  left : ∀ i, A i → (U i ↔ adj G x i)
  right : ∀ i, A i → (U i ↔ adj G y i)
  parity : ∀ k i, P[k]?=some i → (U i ↔ k%2=1)

theorem RowTests.exchanges (h : RowTests G W A (2*t+1))
    (ht : 1≤t) (hx : W x) (hy : W y) (hne : x≠y)
    (h₁ : t≤card (into G A x)) (h₂ : t≤card (into G A y)) :
    ∃ P U, ExchangeSites G A P U x y t := by
  obtain ⟨P,hp,hl,he⟩ := h.tile.first (by omega)
  have hu := h.apart' _ hx
  have hv := h.apart' _ hy
  have ho : x∉P := fun hi => hu (he ▸ hi : A x)
  have ho' : y∉P := fun hi => hv (he ▸ hi : A y)
  have hr := pathWiden hp (T:=fun v => A v ∨ v=x ∨ v=y) (fun _ h => .inl h)
  have hf := h.deny _ _ hx hy hne
  have ht' (i) := hitsInto (G:=G) (x:=i) (P:=P) (S:=A) (by rw [he];intro _ h;exact h)
  have h₁' := Nat.le_trans h₁ (ht' x)
  have h₂' := Nat.le_trans h₂ (ht' y)
  obtain ⟨hc,ha⟩ := exactSites h₁' hl ht (fun h =>
    oddEntryLoss hr (.inr (.inr rfl)) (.inr (.inl rfl)) ho' ho hne.symm hl ht hf h₂'
      (bracketEntry hr (.inr (.inl rfl)) ho h))
  obtain ⟨_,hb⟩ := exactSites h₂' hl ht (fun h =>
    oddEntryLoss hr (.inr (.inl rfl)) (.inr (.inr rfl)) ho ho' hne hl ht hf h₁'
      (bracketEntry hr (.inr (.inr rfl)) ho' h))
  have hs (i) (hi : A i) : into G A x i ↔ adj G x i :=
    ⟨fun h => h.2,fun h => ⟨hi,h⟩⟩
  refine ⟨P,into G A x,hp,he,hl,by have := ht' x;omega,fun _ h => h.1,hu,hv,hne,hs,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (show i∈P by change verts P i;rwa [he])
    exact (hs i hi).trans ((ha j i hj).trans (hb j i hj).symm)
  intro j i hj
  exact (hs i (hp.2.2.1 _ (List.mem_of_getElem? hj))).trans (ha j i hj)


namespace ExchangeSites
variable (h : ExchangeSites G A P U x y t)
include h

theorem flip : ExchangeSites G A P U y x t :=
  ⟨h.track,h.spans,h.length,h.size,h.inner,h.offy,h.offx,h.different.symm,h.right,h.left,h.parity⟩

theorem separated (i) (hi : W i) (hi' : apart W A) : ¬i∈P :=
  fun h' => hi' _ hi (h.track.2.2.1 _ h')

theorem remap (g : Fin n → Fin n)
    (hi : ∀ i j, A i → A j → g i=g j → i=j)
    (hh : ∀ i, U i → g i=i)
    (hs : ∀ i, A i → g i=i ∨ g i=x ∨ g i=y)
    (ht : ∀ i, A i → B (g i)) :
    pathOn G B (P.map g) := by
  have hp := h.track
  refine ⟨by simpa using hp.1,?_,?_,?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb hn he => hn (hi _ _ (hp.2.2.1 _ ha) (hp.2.2.1 _ hb) he)) hp.2.1)
  · intro i h'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
    exact ht j (hp.2.2.1 _ hj)
  have hu {i j} (hm : U i) (hs' : A j) (ha : adj G i j) : adj G (g i) (g j) := by
    rw [hh i hm]
    rcases hs j hs' with hj|hj|hj <;> rw [hj]
    · exact ha
    · exact adjSym ((h.left _ (h.inner _ hm)).mp hm)
    exact adjSym ((h.right _ (h.inner _ hm)).mp hm)
  apply linkOfIndex
  intro k i j hi' hj'
  simp only [List.getElem?_map,Option.map_eq_some_iff] at hi' hj'
  obtain ⟨p,hp',rfl⟩ := hi'
  obtain ⟨q,hq',rfl⟩ := hj'
  have had := indexAdj hp.2.2.2 hp.2.1 hp' hq'
  by_cases he : k%2=1
  · exact hu ((h.parity _ _ hp').mpr he) (hp.2.2.1 _ (List.mem_of_getElem? hq')) had
  exact adjSym (hu ((h.parity _ _ hq').mpr (by omega)) (hp.2.2.1 _ (List.mem_of_getElem? hp')) (adjSym had))

theorem expose (hi : ¬U i) (hj : ¬U j) (hx : i≠x) (hy : i≠y) (hx' : j≠x)
    (hy' : j≠y) : hasPath G (fun v => (A v ∨ v=x ∨ v=y) ∧ v≠i ∧ v≠j) (2*t+1) := by
  let g (a : Fin n) := if a=i then x else if a=j then y else a
  have h₁ := h.offx;have h₂ := h.offy;have h₃ := h.different
  refine ⟨_,h.remap g ?_ ?_ ?_ ?_,by rw [List.length_map,h.length]⟩
  · intro a b ha hb;unfold g;split <;> split <;> grind
  · intro a ha;unfold g;grind
  · intro a _;unfold g;grind
  intro a ha;unfold g;grind

end ExchangeSites


namespace ExchangeSites
variable (h : ExchangeSites G A P U x y t)
include h

theorem replaceOne (hi : ¬U i) (hn : i≠x) : hasPath G
    (fun v => (A v ∨ v=x) ∧ v≠i) (2*t+1) := by
  let g (a : Fin n) := if a=i then x else a
  have h₁ := h.offx
  refine ⟨_,h.remap g ?_ ?_ ?_ ?_,by rw [List.length_map,h.length]⟩
  · intro a b ha hb;unfold g;grind
  · intro a ha;unfold g;grind
  · intro a _;unfold g;grind
  intro a ha;unfold g;grind

theorem unpin (hx : W x) (hy : W y) (_ha : apart W A)
    (hi : ¬U i) (hj : ¬U j) :
    hasPath G (fun v => (W v ∨ A v) ∧ v≠i ∧ v≠j) (2*t+1) := by
  have h₁ := h.offx
  have h₂ := h.offy
  have h₃ := h.different
  by_cases ha₁ : A i
  · by_cases ha₂ : A j
    · obtain ⟨Q,hQ,hl⟩ := h.expose hi hj (by grind) (by grind) (by grind) (by grind)
      exact ⟨Q,pathWiden hQ (by intro v hv;grind),hl⟩
    by_cases h₀ : j=x
    · obtain ⟨Q,hQ,hl⟩ := h.flip.replaceOne hi (by grind)
      exact ⟨Q,pathWiden hQ (by intro v hv;grind),hl⟩
    obtain ⟨Q,hQ,hl⟩ := h.replaceOne hi (by grind)
    exact ⟨Q,pathWiden hQ (by intro v hv;grind),hl⟩
  by_cases ha₂ : A j
  · by_cases h₀ : i=x
    · obtain ⟨Q,hQ,hl⟩ := h.flip.replaceOne hj (by grind)
      exact ⟨Q,pathWiden hQ (by intro v hv;grind),hl⟩
    obtain ⟨Q,hQ,hl⟩ := h.replaceOne hj (by grind)
    exact ⟨Q,pathWiden hQ (by intro v hv;grind),hl⟩
  exact ⟨P,pathWiden h.track (by intro v hv;grind),h.length⟩

end ExchangeSites

end
end MixedForest
