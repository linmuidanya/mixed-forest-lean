import MixedForest.DegreeSets

/-! # Switching an optimized reserve at the central Chvátal index -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem freeDegree (hne : u ≠ v) (hx : free u v x) (h1 : ¬adj R u x) (h2 : ¬adj R v x) :
    deg R x = degreeIn R (free u v) x := by
  have h3 := eraseDegree R (x:=v) (S:=allV n) trivial trivial hx.2
  have h4 := eraseDegree R (x:=u) (S:=without (allV n) v)
    ⟨trivial,hne⟩
    ⟨trivial,hx.2⟩ hx.1
  rw [free_eq] at h4
  rw [degreeIn,inducedUniverse,ite_eq_right h2,Nat.add_zero] at h3
  rw [ite_eq_right h1,Nat.add_zero] at h4
  exact h3.trans h4

theorem twoVerts (h : 2 ≤ card A) : ∃ x y, A x ∧ A y ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have := removeOneCard hx
  obtain ⟨y,hy⟩ := cardPos (S:=without A x) (by omega)
  exact ⟨_,_,hx,hy.1,hy.2.symm⟩

theorem reachesReserve (hr : Reserved c R u v (allV n))
    (hD : countIn R (free u v) + 2*i ≤ UsesColors c) (hi : 0 < i)
    (ha : inside A (free u v)) (hl : 2 ≤ card A)
    (hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1) :
    ∃ x, A x ∧ (adj R u x ∨ adj R v x) := by
  apply Classical.byContradiction
  intro hn
  have hh : ∀ x, A x → deg R x ≤ i-1 := by
    intro x hx
    rw [freeDegree (adjNe hr.pair) (ha x hx) (fun h => hn ⟨_,hx,.inl h⟩)
      (fun h => hn ⟨_,hx,.inr h⟩)]
    exact hd x hx
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts hl
  have := reserveVs hr hr.full hxy
  have := hh x hx
  have := hh y hy
  omega

theorem reservePriceExact (hr : Reserved c R u v (allV n)) :
    UsesColors c = countIn R (free u v) +
      degreeIn R (without (allV n) v) u + degreeIn R (without (allV n) u) v + 1 := by
  have h1 := eraseCount R (allV n) v
  have h2 := eraseCount R (without (allV n) v) u
  have h3 := eraseDegree R (S:=allV n) (x:=u) (y:=v) trivial trivial (adjNe hr.pair).symm
  rw [free_eq] at h2
  rw [ite_eq_left hr.pair] at h3
  rw [countAllEdges,repSize hr.full] at h1
  omega

theorem largeEnd (hr : Reserved c R u v (allV n))
    (hD : countIn R (free u v) + 2*i ≤ UsesColors c) (hi : 0 < i)
    (hu : i ≤ degreeIn R (without (allV n) v) u)
    (ha : inside A (free u v)) (hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1) :
    card A ≤ i+1 := by
  apply Nat.le_of_not_gt
  intro hc
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  let T := neighbors (induced R (without (allV n) v)) u
  have hh : card T ≤ i := by
    apply Nat.le_of_not_gt
    intro ht
    have hj : ∀ y, A y → adj R u y := by
      intro y hy
      apply Classical.byContradiction
      intro hn
      have := hr.oneEnd trivial (ha _ hy)
      rw [ite_eq_right hn] at this
      have := hd _ hy
      change i < degreeIn R (without (allV n) v) u at ht
      omega
    have h1 : card A ≤ degreeIn R (without (allV n) v) u :=
      cardMono fun y hy => indAdj.mpr ⟨hj y hy,⟨trivial,adjNe hr.pair⟩,trivial,(ha y hy).2⟩
    have h2 := hr.oneEnd trivial (ha _ hx)
    rw [ite_eq_left (hj _ hx)] at h2
    have := hd _ hx
    omega
  have := cardAfter A T
  have ht : 2 ≤ card (diffV A T) := by omega
  obtain ⟨y,hy,he⟩ := reachesReserve hr hD hi (fun _ h => ha _ h.1) ht (fun _ h => hd _ h.1)
  have hn : ¬adj R u y := fun h =>
    hy.2 (indAdj.mpr ⟨h,⟨trivial,adjNe hr.pair⟩,trivial,(ha _ hy.1).2⟩)
  have h2 := hr.oneEnd trivial (ha y hy.1)
  rw [ite_eq_right hn,ite_eq_left (he.resolve_left hn)] at h2
  have := hd _ hy.1
  omega

theorem fewLow (hr : Reserved c R u v (allV n))
    (hD : countIn R (free u v) + 2*i ≤ UsesColors c) (hi : 0 < i)
    (ha : inside A (free u v)) (hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1) :
    card A ≤ i+1 := by
  by_cases hu : i ≤ degreeIn R (without (allV n) v) u
  · exact largeEnd hr hD hi hu ha hd
  have h1 := reservePriceExact hr
  apply largeEnd hr.symm (by rw [free_symm];exact hD) hi (by omega)
  · rw [free_symm];exact ha
  rw [free_symm]
  exact hd


theorem oneInnerEdge (he : countIn G L = 1) :
    ∃ p q, L p ∧ L q ∧ adj G p q ∧ ∀ x, L x → free p q x → ∀ y, L y → ¬adj G x y := by
  obtain ⟨e,ht⟩ := List.length_eq_one_iff.mp (show (edges (induced G L)).length = 1 from he)
  have h : induced G L e := (memEdges _).mp (by rw [ht];simp)
  refine ⟨_,_,h.2.1,h.2.2,edgeAdj h.1,?_⟩
  intro x hx hf y hy ha
  obtain ⟨f,hf',hf''⟩ := indAdj.mpr ⟨ha,hx,hy⟩
  have h1 := (memEdges _).mpr hf''
  rw [ht,List.mem_singleton] at h1
  subst f
  rcases pairVertices hf' with h|h
  · exact hf.1 h.1.symm
  exact hf.2 h.2.symm

theorem appendFormerPair (hr : rep c R) (hu : adj R u v) (hp : adj R p q)
    (ha : free u v p) (hb : free u v q) (hv : adj R v x)
    {P : WalkList n} (hP : pathOn R S P) (hx : P.head? = some x) (hs : inside S (free u v))
    (ht : inside S (free p q)) (h2 : 2 ∈ F) (hc : P.length + 4 = F.sum) : HasRainbowCopy c F := by
  have h1 := pathPrepend (pathWiden hP ht) hx hv ⟨ha.2.symm,hb.2.symm⟩
    (fun h => (hs _ (hP.2.2.1 _ h)).2 rfl)
  have h2' := pathPrepend h1 rfl hu ⟨ha.1.symm,hb.1.symm⟩ (by
    simp [adjNe hu]
    exact fun h => (hs _ (hP.2.2.1 _ h)).1 rfl)
  exact pathAndPair hr hp h2 ⟨_,h2',rfl⟩ (by simp; omega)

theorem swapOrdinary (hr : Reserved c R u v (allV n)) (hl : inside L (free u v))
    (hi : 2 ≤ i) (hsize : card L = i+2) (hsmall : card (diffV (free u v) L) = i-1)
    (he : countIn R L ≤ 1) (hd : ∀ x, free u v x → i-1 ≤ degreeIn R (free u v) x)
    (h2 : 2 ∈ F) (hsum : F.sum = 2*i+3)
    (hD : countIn R (free u v) + 2*i ≤ UsesColors c) :
    HasRainbowCopy c F := by
  let S := free u v
  let A := diffV S L
  have h1 : ∀ x, L x → (∀ y, L y → ¬adj R x y) →
      degreeIn R S x ≤ i-1 ∧ ∀ y, A y → adj R x y := by
    intro x hx hn
    have hh : degreeIn R S x ≤ card A :=
      cardMono fun y h => ⟨(indAdj.mp h).2.2,fun hy => hn _ hy (indAdj.mp h).1⟩
    rw [show card A = i-1 from hsmall] at hh
    exact ⟨hh,lonelyFull (by rw [show card A = i-1 from hsmall]; exact hd _ (hl x hx)) hn⟩
  by_cases h : countIn R L = 0
  · have := fewLow hr hD (by omega) hl (fun x hx => (h1 x hx (fun _ => noEdges h hx)).1)
    omega
  obtain ⟨p,q,hp,hq,hpq,hn⟩ := oneInnerEdge (G:=R) (L:=L) (by omega)
  let T := without (without L p) q
  have ht : card T = i := by
    have := removeOneCard hp
    have := removeOneCard (X:=without L p) (x:=q) ⟨hq,(adjNe hpq).symm⟩
    unfold T; omega
  have hg : ∀ x, T x → degreeIn R S x ≤ i-1 ∧ ∀ y, A y → adj R x y :=
    fun x hx => h1 x hx.1.1 (hn _ hx.1.1 ⟨hx.1.2,hx.2⟩)
  have hT : inside T S := fun x hx => hl _ hx.1.1
  obtain ⟨x,hx,hg'⟩ := reachesReserve hr hD (by omega) hT (by omega) (fun x hx => (hg x hx).1)
  have haa : card A = i-1 := hsmall
  have hcut : fullCut R A T := fun a b ha hb => adjSym ((hg b hb).2 a ha)
  obtain ⟨P,hpP,hxP,hcP⟩ := startFull R hx hcut (by omega) (by omega)
  have hS := onUnion hT (diff_in S L)
  have hQ : inside (unionV T A) (free p q) := by
    intro y hy
    rcases hy with hy|hy
    · exact ⟨hy.1.2,hy.2⟩
    exact ⟨fun e => hy.2 (e.symm ▸ hp),fun e => hy.2 (e.symm ▸ hq)⟩
  rcases hg' with h | h
  · have h' : inside (unionV T A) (free v u) := by rw [free_symm];exact hS
    exact appendFormerPair hr.full (adjSym hr.pair) hpq
      ⟨(hl _ hp).2,(hl _ hp).1⟩ ⟨(hl _ hq).2,(hl _ hq).1⟩ h hpP hxP h' hQ h2 (by omega)
  exact appendFormerPair hr.full hr.pair hpq (hl _ hp) (hl _ hq) h hpP hxP hS hQ h2 (by omega)

end
end MixedForest
