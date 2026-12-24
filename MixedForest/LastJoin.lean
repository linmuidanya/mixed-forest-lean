import MixedForest.FullGaps

/-! # Spending the reserve color to join two closed components -/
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


theorem spareContact (hr : rep c R) (hp : u≠v)
    (hc : countIn R (free u v)+1<UsesColors c) :
    ∃ i j, ¬free u v i ∧ free u v j ∧ adj R i j := by
  let X := outside (free u v)
  have hs : card X=2 := by
    have := cardOutside (free u v);have := free_card hp;unfold X;omega
  have he := contactsAll R (free u v)
  have hm := countCap R X
  rw [hs,show chooseTwo 2=1 by decide] at hm
  rw [repSize hr] at he
  apply Classical.byContradiction;intro h
  have hh : noCross R X (free u v) := fun i j hi hj he => h ⟨i,j,hi,hj,he⟩
  unfold X at *
  rw [hh.zero] at he;omega

theorem swapRetain {e r : Edge n} (hr : rep c R) (hh : R r) (hc : c r=c e)
    (hp : pathOn R S P) (he : ¬endsIn (verts P) r) : pathOn (swapIn c R e) S P := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  intro a ha
  apply Classical.byContradiction;intro hn
  have hx := swapLost hr hh hc (hp.2.2.2 a ha) hn
  subst a
  exact he ⟨pathEnds ha _ (.inl rfl),pathEnds ha _ (.inr rfl)⟩

theorem reserveConnect (hr : Merged c R u v) (hf : 2∈F)
    (hp : cycleOn R (free u v) P) (hq : cycleOn R (free u v) Q)
    (ha : apart (verts P) (verts Q)) (hl : P.length+Q.length+1=F.sum)
    (hi : ¬free u v i) (hj : j∈P) (hs : adj R i j)
    (hn : ∀ x y e, x∈P → y∈Q → e∈edgeBetween x y → ¬linkedPairs R (free u v) e) :
    HasRainbowCopy c F := by
  obtain ⟨L,hL,h₁,hj'⟩ := cycleStart (allCycle hp) hj
  let a := L.getLast hL.1
  have ha' : a∈P := h₁.mem_iff.mpr (List.getLast_mem hL.1)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil Q (by intro he;have := hq.1;rw [he] at this;simp at this)
  obtain ⟨e,he⟩ := getEdge (show a≠y by intro h;subst y;exact ha a ha' hy)
  have hlink := hn a y e ha' hy he
  have hxy : adj (swapIn c R e) a y := ⟨e,he,.inl rfl⟩
  obtain ⟨r,hrr,hr'⟩ := hr.pair
  by_cases hc : c r=c e
  · obtain ⟨D,hD,h₂,hy'⟩ := cycleStart (allCycle hq) hy
    have hv : i∉L := fun h => hi (hp.2.2.1 _ (h₁.mem_iff.mpr h))
    have h₀ := pathPrepend hL hj' hs trivial hv
    have hx : ¬endsIn (verts (i::L)) r := by
      intro hh
      have hy : ∀ z∈i::L, z=i ∨ free u v z := fun z h =>
        (List.mem_cons.mp h).imp_right (fun h => hp.2.2.1 z (h₁.mem_iff.mpr h))
      have hf₁ := hy _ hh.1;have hf₂ := hy _ hh.2
      have ht := adjNe hr.pair
      unfold free at hf₁ hf₂
      rcases pairVertices hrr with h|h <;> grind
    have hw : ¬endsIn (verts D) r := by
      intro hh
      have ht := hq.2.2.1 _ (h₂.mem_iff.mpr hh.1)
      unfold free at ht
      rcases pairVertices hrr with h|h <;> grind
    have hθ : (i::L).getLast?=some a := by
      rw [List.getLast?_cons_of_ne_nil hL.1];exact List.getLast?_eq_some_getLast hL.1
    have hd := kpJoin (swapRetain hr.full hr' hc h₀ hx) (swapRetain hr.full hr' hc hD hw)
      hθ hy' hxy (by
        intro z hz hm
        have hz' := h₂.mem_iff.mpr hm
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hi (hq.2.2.1 _ hz')
        exact ha _ (h₁.mem_iff.mpr hz) hz')
    exact pathForce (exchange hr.full e) ⟨_,hd,by
      have := h₁.length_eq;have := h₂.length_eq;simp;omega⟩
  have hv := hp.2.2.1 _ ha'
  have hw := hq.2.2.1 _ hy
  obtain ⟨D,hD,h₂,hd⟩ := cycleStart (hr.cycleSwap he hv hw hlink hp) ha'
  obtain ⟨T,hT,h₃,ht⟩ := cycleStart (hr.cycleSwap he hv hw hlink hq) hy
  have h₄ : inside (verts D) (free u v) := fun _ h => hp.2.2.1 _ (h₂.mem_iff.mpr h)
  have h₅ : inside (verts T) (free u v) := fun _ h => hq.2.2.1 _ (h₃.mem_iff.mpr h)
  have hz := kpJoin (pathReverse (pathWiden (vertexSupport hD) h₄))
    (pathWiden (vertexSupport hT) h₅) (List.getLast?_reverse.trans hd) ht hxy
    (fun _ h => fun h' => ha _ (h₂.mem_iff.mpr (List.mem_reverse.mp h)) (h₃.mem_iff.mpr h'))
  have hres : adj (swapIn c R e) u v := ⟨r,hrr,.inr ⟨hr',hc⟩⟩
  have hl₁ := h₂.length_eq;have hl₂ := h₃.length_eq;have hl₃ := hp.1
  exact pathAndPair (exchange hr.full e) hres hf
    (pathLengthDown hz (k:=F.sum-2) (by omega) (by simp;omega)) (by omega)


theorem reserveCliques (hr : Merged c R u v) (hf : 2∈F)
    (hp : cycleOn R (free u v) P)
    (ht : component R (free u v) (verts P))
    (hl : card (free u v)+1=F.sum)
    (hk : countIn R (free u v)+1<UsesColors c)
    (hm : hasCycle R (diffV (free u v) (verts P)) (card (diffV (free u v) (verts P)))) :
    HasRainbowCopy c F := by
  obtain ⟨Q,hQ,hq⟩ := hm
  have h₂ := cardSubtract ht.1
  have h₃ := cardList hp.2.1
  have ht' : verts Q=diffV (free u v) (verts P) :=
    equalSupport hQ.2.2.1 ((cardList hQ.2.1).trans hq)
  have ha : apart (verts P) (verts Q) := by rw [ht'];exact cutApart _ _
  have hQ' := cycleWiden hQ (diff_in _ _)
  obtain ⟨i,j,hi,hj,hs⟩ := spareContact hr.full (adjNe hr.pair) hk
  by_cases hy : j∈P
  · apply reserveConnect hr hf hp hQ' ha (by omega) hi hy hs
    intro x y e hx hy he h
    exact ha _ (((linkedIn he).mp h _ (compClosed ht)).mp hx) hy
  have hy' : j∈Q := show verts Q j from ht'.symm ▸ (show diffV (free u v) (verts P) j from ⟨hj,hy⟩)
  apply reserveConnect hr hf hQ' hp (fun _ h h' => ha _ h' h) (by omega) hi hy' hs
  intro x y e hx hy he h
  exact ha _ (((linkedIn he).mp h _ (compClosed ht)).mpr hy) hx

end
end MixedForest
