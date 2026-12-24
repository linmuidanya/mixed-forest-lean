import MixedForest.TwoPrices

/-! # A triple based at a cycle vertex and the deficient-contact endpoint -/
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


theorem noTripleCost (hf : IsMixed F) (hh : 3∉F) :
    2*oddCount F + evenCount F ≤ matchingBudget F := by
  obtain ⟨J,L,hp,he,ho,_,hl,_⟩ := splitParity F
  have hj := sumAtLeast (F:=J) (d:=2) (fun i h => hf.1 i (hp.mem_iff.mpr (List.mem_append_left _ h)))
  have hL := sumAtLeast (F:=L) (d:=5) (by
    intro i hi
    have hv := hp.mem_iff.mpr (List.mem_append_right _ hi)
    have := hf.1 i hv
    have hn : i≠3 := by intro h;subst i;contradiction
    have := ho i hi;omega)
  have := count_components F
  have hm := hp.length_eq
  rw [List.length_append] at hm
  have hu := perm_total hp
  rw [List.sum_append] at hu
  have := sum_eq_twice_budget_add_oddCount F
  omega

theorem extract3 (h₂ : 2∈F) (h₃ : 3∈F) : ∃ J, F.Perm (2::3::J) :=
  ⟨_,(List.perm_cons_erase h₂).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (by decide : 3≠2)).mpr h₃)).cons 2)⟩

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem common (hd : d=1) (hh : 3∈F)
    (hi : diffV (free u v) (verts C) i) (hj : diffV (free u v) (verts C) j)
    (hz : into R (verts C) i z) (he : adj R j z) : i=j := by
  apply Classical.byContradiction; intro hn
  obtain ⟨J,hf⟩ := extract3 h.pair hh
  have hs := h.dimensions
  have hr := h.orders
  have hl := perm_total hf
  simp only [List.sum_cons] at hl
  obtain ⟨P,hP,hq⟩ := dcRotate h.orbit.best.1 hz.1
  have hp : pathOn R (free u v) P := kpRight (A:=[z]) (dcOpen hP).1
    (by have := hq.length_eq;simp at this;intro h;subst P;simp at this;omega)
  have hv := path3 hi.1 (h.insideC _ hz.1) hj.1 hz.2 (adjSym he) hn
  have hb : P.length=J.sum := by have := hq.length_eq;simp at this;omega
  have ha : apart (verts [i,z,j]) (verts P) := by
    intro a ha hmem
    have h' := hq.mem_iff.mpr (List.mem_cons_of_mem _ hmem)
    have ht : z∉P := (List.nodup_cons.mp hP.2.1).1
    simp [verts] at ha
    rcases ha with rfl|rfl|rfl
    · exact hi.2 h'
    · exact ht hmem
    exact hj.2 h'
  apply h.avoid
  apply packWithReserve h.res.full h.res.pair hf
  exact (Packs.cons (ownPath hv) rfl (Packs.cut (ownPath hp) hb) ha).mono
    (fun _ hu => hu.elim (hv.2.2.1 _) (hp.2.2.1 _))

theorem contactWhenTriple (hd : d=1) (hh : 3∈F) :
    2*contacts R (diffV (free u v) (verts C)) (verts C)≤C.length := by
  let X := diffV (free u v) (verts C)
  let A := fun z => verts C z ∧ ∃ i, X i ∧ adj R i z
  have ha : inside A (verts C) := fun _ hi => hi.1
  have hb : apart X (verts C) := fun _ hi => hi.2
  have hc : apart A X := fun i hi hv => hb i hv hi.1
  have hm := contactsMax (G:=R) hc (k:=1) (by
    rintro z ⟨hz,i,hi,he⟩
    have hi' : inside (into R X z) (verts [i]) := fun _ hv =>
      List.mem_singleton.mpr (h.common hd hh hv.1 hi ⟨hz,adjSym hv.2⟩ he)
    exact Nat.le_trans (cardMono hi') (by rw [cardList (by simp)];simp))
  have hs := h.orbit.separated ha (by
    rintro z ⟨hz,i,hi,he⟩ ⟨_,j,hj,hf⟩
    exact h.banAdjacent hd hi hj ⟨hz,he⟩ hf)
  rw [contacts_subset (G:=R) hb (fun i j hi hj he => ⟨hj,i,hi,he⟩) ha,contacts_comm]
  omega
end EdgeCycle

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem atLeastBudget (hp : 2≤p) : b≤p := by
  apply Nat.le_of_not_gt;intro hl
  obtain ⟨hb,hp',he,hs,hd,hw,hE⟩ := h.below hp hl
  have ht : 3∈F := by
    apply Classical.byContradiction;intro hh
    have := noTripleCost h.mixed hh
    have := h.odds;have := h.budget;have ht := h.flag
    have hu : 0<evenCount F := count_even_pos.mpr h.mixed.2.2
    unfold soleExtra at ht;split at ht <;> omega
  obtain ⟨hn,_⟩ := h.singletons hd hp (by omega : 1<p) (by rw [hw,hp'];omega)
  have := h.contactWhenTriple hd ht
  have hx := h.exterior
  rw [hn.insideZero] at hx
  have := h.len
  omega
end EdgeCycle

end
end MixedForest
