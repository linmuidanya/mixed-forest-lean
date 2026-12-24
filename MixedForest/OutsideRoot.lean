import MixedForest.ContactSpacing

/-! # Excluding nontrivial exterior components in the linear range -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {C P : WalkList n} {d N q₀ : Nat} {f : Fin n → Fin n}

def hasRoot (G : Graph n) (S : VSet n) (x : Fin n) : Prop :=
  ∃ a, S a ∧ adj G x a

theorem partTouches (hg : connected G (allV n)) (ha : 0<card S)
    (hc : component G (outside S) A) : ∃ x, A x ∧ hasRoot G S x := by
  apply Classical.byContradiction;intro hn
  obtain ⟨x,hx⟩ := hc.2.1.1
  obtain ⟨a,ha⟩ := cardPos ha
  have hi := propagate hg (x:=x) trivial hx (by
    intro u v hu _ _ he
    by_cases hv : S v
    · exact (hn ⟨u,hu,v,hv,he⟩).elim
    exact hc.2.2 _ _ hu hv he)
  exact hc.1 a (hi a trivial) ha

theorem touchingEdge (hg : connected G (allV n)) (ha : 0<card S)
    (hn : ¬noCross G (outside S) (outside S)) :
    ∃ x y, outside S x ∧ outside S y ∧ hasRoot G S x ∧ adj G x y := by
  unfold noCross at hn
  simp only [Classical.not_forall,not_not] at hn
  obtain ⟨u,v,hu,hv,he⟩ := hn
  obtain ⟨A,hc,hu'⟩ := componentAt G hu
  have hv' := hc.2.2 _ _ hu' hv he
  obtain ⟨x,hx,hr⟩ := partTouches hg ha hc
  refine ⟨x,?_⟩
  apply Classical.byContradiction;intro hn
  have h := propagate (T:=fun z => z=x) hc.2.1 hx rfl (by
    intro i j hi _ hj he
    change i=x at hi;subst i
    exact (hn ⟨j,hc.1 x hx,hc.1 j hj,hr,he⟩).elim)
  exact adjNe he ((h u hu').trans (h v hv').symm)

theorem rootLongest (hg : connected G (allV n)) (ha : 0<card S)
    (hn : ¬noCross G (outside S) (outside S)) :
    ∃ x y l, 2≤l ∧ hasRoot G S x ∧ pathTerm G (outside S) x l y ∧
      ∀ z, hasRoot G S z → pinned G (outside S) z l := by
  let H (l : Nat) := ∃ x y, hasRoot G S x ∧ pathTerm G (outside S) x l y
  obtain ⟨x,y,hx,hy,he,hxy⟩ := touchingEdge hg ha hn
  have hh : H 2 := ⟨x,y,he,_,path2 hx hy hxy,rfl,rfl,rfl⟩
  have hb : ∀ l, H l → l≤n := by
    rintro l ⟨x,y,hx,P,hP,_,_,rfl⟩
    rw [←cardList hP.2.1]
    exact Nat.le_trans (cardMono hP.2.2.1) (by have := cardOutside S;omega)
  obtain ⟨l,⟨u,v,hu,hp⟩,hm⟩ := attain H n ⟨2,hh⟩ hb
  exact ⟨u,v,l,hm _ hh,hu,hp,fun z hz P hp he =>
    hm _ ⟨z,P.getLast hp.1,hz,P,hp,he,List.getLast?_eq_some_getLast hp.1,rfl⟩⟩

theorem cycleAppend (hc : cycleOn G (allV n) C) (hr : hasRoot G (verts C) x)
    (hp : pathTerm G (outside (verts C)) x k y) :
    hasPath G (allV n) (C.length+k) := by
  obtain ⟨a,ha,he⟩ := hr
  obtain ⟨D,hD,hp'⟩ := dcRotate hc ha
  obtain ⟨P,hP,hhd,_,rfl⟩ := hp
  have hv := pathReverse (dcOpen hD).1
  have hq := kpJoin hv (pathWiden hP (fun _ _ => trivial)) (by simp) hhd (adjSym he) (by
    intro v hv hP';exact hP.2.2.1 _ hP' (hp'.mem_iff.mpr (List.mem_reverse.mp hv)))
  exact ⟨_,hq,by rw [List.length_append,List.length_reverse,hp'.length_eq]⟩

theorem Orbit.outsideIndependent (h : Orbit G (allV n) C f)
    (hc : connected G (allV n)) (hd : ∀ x, d≤deg G x)
    (hm : 2*d≤C.length) (hn : N=2*d+q₀+2) (hb : 2*q₀+1≤d)
    (hh : q₀+3≤d) (hno : ¬hasPath G (allV n) N) :
    noCross G (outside (verts C)) (outside (verts C)) := by
  apply Classical.byContradiction;intro he
  obtain ⟨x,y,l,hl,hx,hp,hmax⟩ := rootLongest hc
    (by rw [cardList h.best.1.2.1];omega) he
  have hlen : C.length+l<N := by
    obtain ⟨P,hP,hq⟩ := cycleAppend h.best.1 hx hp
    exact Nat.lt_of_not_ge fun h => hno (pathLengthDown hP (by omega) (by omega))
  have dy := hp.degree (hmax x hx)
  have ey := upperDegreeSplit G (S:=verts C) hp.mem
  have hy := hd y
  have hy' : hasRoot G (verts C) y := cardPos (S:=into G (verts C) y) (by omega)
  have dx := hp.flip.degree (hmax y hy')
  have ex := upperDegreeSplit G (S:=verts C) hp.flip.mem
  have hx' := hd x
  obtain ⟨P,hP,hu,hv,rfl⟩ := hp
  obtain ⟨h₁,h₂⟩ := h.tailLengths (by omega) (pathWiden hP (fun _ _ => trivial)) hP.2.2.1 hu hv hl
  by_cases h : 3≤P.length
  · have := h₂ h;omega
  omega

end
end MixedForest
