import MixedForest.FoldRow

/-!
# Ties between optimal reserves

After maximizing the number of edges away from the reserve, maximize
the number of pairs connected away from it. A host edge between two
different components then cannot have a color of any residual cycle.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {P Q : WalkList n} {e f : Edge n}

def sealedSet (G : Graph n) (S B : VSet n) : Prop :=
  ∀ i j, B i → S i → S j → adj G i j → B j

def linkedPairs (G : Graph n) (S : VSet n) : Graph n :=
  fun e => ∀ B, sealedSet G S B → (B e.val.1 ↔ B e.val.2)

structure Merged (c : Coloring n) (R : Graph n) (u v : Fin n) : Prop
    extends Reserved c R u v (allV n) where
  tie : ∀ H, Reserved c H u v (allV n) →
    size (linkedPairs H (free u v)) ≤ size (linkedPairs R (free u v))

theorem getMerged (c : Coloring n) (hn : 2 ≤ n) :
    ∃ R u v, Merged c R u v := by
  obtain ⟨R,u,v,hr⟩ := getReserve c hn
  let P (i : Nat) := ∃ G, Reserved c G u v (allV n) ∧ size (linkedPairs G (free u v)) = i
  have hb : ∀ i, P i → i ≤ size (complete n) := by
    rintro _ ⟨G,_,rfl⟩
    exact monoSize fun _ _ => trivial
  obtain ⟨_,⟨G,hg,rfl⟩,ho⟩ := attain P _ ⟨_,R,hr,rfl⟩ hb
  exact ⟨G,u,v,hg,fun H hh => ho _ ⟨H,hh,rfl⟩⟩

theorem allCycle (hp : cycleOn R S P) : cycleOn R (allV n) P :=
  ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩

theorem cycleV (hf : cycleGraph P f) : endsIn (verts P) f := by
  have hh : ∀ v, incident f v → v ∈ P := by
    intro v hv
    have hx := pathEnds (p:=P ++ P.take 1) hf v hv
    exact (List.mem_append.mp hx).elim id List.mem_of_mem_take
  exact ⟨hh _ (.inl rfl),hh _ (.inr rfl)⟩

theorem linkedIn (he : e ∈ edgeBetween x y) :
    linkedPairs R S e ↔ ∀ B, sealedSet R S B → (B x ↔ B y) := by
  unfold linkedPairs
  rcases pairVertices he with h | h <;> grind

theorem sizeStrict (hh : subgraph G H) (he : H e) (hn : ¬G e) : size G < size H := by
  have hd := List.nodup_cons.mpr
    ⟨fun h => hn ((memEdges e).mp h),edgeListNodup G⟩
  have h := lenSubset (r:=edges H) hd (by
    intro i hi
    exact (memEdges i).mpr ((List.mem_cons.mp hi).elim (fun h => h.symm ▸ he)
      (fun h => hh i ((memEdges i).mp h))))
  exact h

theorem swapLost {xE : Edge n} (hr : rep c R) (hf : R f) (hc : c f = c e)
    (hg : R xE) (hn : ¬swapIn c R e xE) : xE = f := by
  exact repInject hr.1 hg hf (by
    apply Classical.byContradiction
    intro h
    exact hn (.inr ⟨hg,fun h' => h (h'.trans hc.symm)⟩))

theorem swapPreserve (hr : rep c R) (hf : R f) (hc : c f = c e)
    (he : endsIn S e) (hn : ¬R e) :
    countIn R S ≤ countIn (swapIn c R e) S := by
  have hd := List.nodup_cons.mpr
    ⟨fun h => hn ((memEdges (G:=induced R S) e).mp h).1,edgeListNodup (induced R S)⟩
  have h := lenSubset (r:= f :: edges (induced (swapIn c R e) S)) hd (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨.inl rfl,he⟩)
    have hg := (memEdges i).mp hi
    by_cases hh : swapIn c R e i
    · exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨hh,hg.2⟩)
    · exact List.mem_cons.mpr (.inl (swapLost hr hf hc hg.1 hh)))
  simpa [countIn,size] using h


theorem linkedSwap (hr : rep c R) (hp : cycleOn R S P)
    (hf : cycleGraph P f) (hc : c f = c e) :
    subgraph (linkedPairs R S) (linkedPairs (swapIn c R e) S) := by
  obtain ⟨Q,hq,hperm⟩ := cycleAvoidColor (allCycle hp) hr e
  have hsub : inside (verts Q) S := fun z hz => hp.2.2.1 _ (hperm.mem_iff.mpr hz)
  intro i hi B hB
  apply hi
  intro a b ha has hbs hab
  by_cases hg : adj (swapIn c R e) a b
  · exact hB a b ha has hbs hg
  obtain ⟨g,hg',hgR⟩ := hab
  have heg := swapLost hr (hp.2.2.2 _ hf) hc hgR (fun h => hg ⟨g,hg',h⟩)
  subst g
  have hh := cycleV hf
  have hQ : verts Q a ∧ verts Q b := by
    have ha' : verts Q f.val.1 := hperm.mem_iff.mp hh.1
    have hb' : verts Q f.val.2 := hperm.mem_iff.mp hh.2
    rcases pairVertices hg' with h | h <;> grind
  exact propagate (pathVertexConnected hq) hQ.1 ha
    (fun i j hi h1 h2 h => hB i j hi (hsub _ h1) (hsub _ h2) h) _ hQ.2

theorem Merged.fresh (hr : Merged c R u v)
    (he : e ∈ edgeBetween x y) (hx : free u v x) (hy : free u v y)
    (hn : ¬linkedPairs R (free u v) e)
    (hp : cycleOn R (free u v) P) (hf : cycleGraph P f) :
    c f ≠ c e := by
  intro hc
  have he' : endsIn (free u v) e := by
    unfold endsIn
    rcases pairVertices he with h | h <;> grind
  have hlink : ∀ G : Graph n, G e → linkedPairs G (free u v) e := by
    intro G hg
    apply (linkedIn he).mpr
    intro B hB
    exact ⟨fun hh => hB x y hh hx hy ⟨e,he,hg⟩, fun hh =>
      hB y x hh hy hx (adjSym ⟨e,he,hg⟩)⟩
  have hl := swapPreserve hr.full (hp.2.2.2 _ hf) hc he' (fun h => hn (hlink R h))
  have hp' : adj (swapIn c R e) u v := by
    obtain ⟨g,hg,hR⟩ := hr.pair
    refine ⟨g,hg,Classical.byContradiction ?_⟩
    intro h
    have heg := swapLost hr.full (hp.2.2.2 _ hf) hc hR h
    subst g
    have hh := (hp.2.2.1 _ (cycleV hf).1).1
    have hh' := (hp.2.2.1 _ (cycleV hf).1).2
    rcases pairVertices hg with h' | h' <;> grind
  have ht := hr.tie (swapIn c R e) ⟨exchange hr.full e,hp',trivial,trivial,fun H a b h1 h2 h3 h4 =>
    Nat.le_trans (hr.best H a b h1 h2 h3 h4) hl⟩
  exact Nat.not_lt_of_ge ht (sizeStrict (linkedSwap hr.full hp hf hc)
    (hlink _ (.inl rfl)) hn)

theorem Merged.cycleSwap (hr : Merged c R u v)
    (he : e ∈ edgeBetween x y) (hx : free u v x) (hy : free u v y)
    (hn : ¬linkedPairs R (free u v) e)
    (hp : cycleOn R (free u v) P) : cycleOn (swapIn c R e) (allV n) P :=
  ⟨hp.1,hp.2.1,fun _ _ => trivial,fun _ h =>
    .inr ⟨hp.2.2.2 _ h,hr.fresh he hx hy hn hp h⟩⟩

theorem sumCycles (hr : Merged c R u v)
    (hno : ¬HasRainbowCopy c F) (hF : 0 < F.sum)
    (hp : cycleOn R (free u v) P) (hq : cycleOn R (free u v) Q)
    (hb : sealedSet R (free u v) S) (h1 : inside (verts P) S)
    (h2 : apart (verts Q) S) : P.length + Q.length < F.sum := by
  have hpl := hp.1
  have hql := hq.1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (show P ≠ [] by intro h; simp [h] at hpl)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (show Q ≠ [] by intro h; simp [h] at hql)
  have hs := h1 x hx
  have ht : ¬S y := h2 y hy
  obtain ⟨e,he⟩ := getEdge (show x ≠ y by intro h; exact ht (h ▸ hs))
  have hl : ¬linkedPairs R (free u v) e := fun h => ht (((linkedIn he).mp h S hb).mp hs)
  have hsw {T : WalkList n} := hr.cycleSwap (P:=T) he (hp.2.2.1 _ hx) (hq.2.2.1 _ hy) hl
  obtain ⟨P',hp',pe,px⟩ := cycleStart (hsw hp) hx
  obtain ⟨Q',hq',qe,qy⟩ := cycleStart (hsw hq) hy
  have hd : apart (verts P'.reverse) (verts Q') := by
    intro i hi hj
    exact h2 _ (qe.mem_iff.mpr hj) (h1 _ (pe.mem_iff.mpr (List.mem_reverse.mp hi)))
  have hj := kpJoin (vineReversePath hp') hq' (List.getLast?_reverse.trans px) qy
    ⟨e,he,.inl rfl⟩ hd
  exact Nat.lt_of_not_ge fun hge => hno (pathForce (exchange hr.full e)
    (pathLengthDown hj hF (by simpa [pe.length_eq,qe.length_eq] using hge)))

end
end MixedForest
