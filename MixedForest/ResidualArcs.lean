import MixedForest.EdgeLater

/-! # A genuine edge and disjoint cycle attachments -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {C P : WalkList n} {f : Fin n → Fin n}

theorem combineSupport (hc : cycleOn G (allV n) C) (ha : hasRoot G (verts C) x)
    (hp : pathOn G (outside (verts C)) P) (hu : P.head?=some x) :
    hasPath G (unionV (verts C) (verts P)) (C.length+P.length) := by
  obtain ⟨a,ha,he⟩ := ha
  obtain ⟨D,hD,hq⟩ := dcRotate hc ha
  have h₁ := pathReverse (dcOpen hD).1
  have h₂ : pathOn G (unionV (verts C) (verts P)) (a::D).reverse :=
    ⟨h₁.1,h₁.2.1,fun _ h => .inl (hq.mem_iff.mpr (List.mem_reverse.mp h)),h₁.2.2.2⟩
  have ht := kpJoin h₂ (pathWiden (supportedPath hp) (fun _ h => .inr h))
    (by simp) hu (adjSym he) (by
      intro v hv hP';exact hp.2.2.1 _ hP' (hq.mem_iff.mpr (List.mem_reverse.mp hv)))
  exact ⟨_,ht,by rw [List.length_append,List.length_reverse,hq.length_eq]⟩

theorem afterRootIndependent (hr : rep c G) (hf : IsMixed F) (h₂ : 2∈F)
    (ha : ¬HasRainbowCopy c F) (hp : hasPath G S k) (hk : F.sum≤k+2) :
    noCross G (outside S) (outside S) := by
  intro x y hx hy he
  have hv : F.Perm ([2]++F.erase 2) := List.perm_cons_erase h₂
  have hs := perm_total hv;rw [List.sum_append] at hs
  have h₁ : [2].sum=2 := rfl
  have := hf.sizes.2.2.1
  exact ha (groupPacking hr hv (by omega) (by omega) (fun _ h h' => h h')
    ⟨_,path2 hx hy he,rfl⟩ hp (by simp) (by omega))

theorem outsideAfter (hr : rep c G) (hf : IsMixed F) (h₂ : 2∈F)
    (ha : ¬HasRainbowCopy c F) (hc : cycleOn G (allV n) C) (hX : hasRoot G (verts C) x)
    (hp : pathOn G (outside (verts C)) P) (hu : P.head?=some x)
    (hk : F.sum≤C.length+P.length+2) (hn : C.length+P.length<n)
    (hs : ∀ z∈P, ∀ y, outside (verts C) y → y∉P → ¬adj G z y)
    (hd : ∀ z, k≤deg G z) : ∃ u, u∉C ∧ u∉P ∧ k≤card (into G (verts C) u) := by
  have h₁ := afterRootIndependent hr hf h₂ ha (combineSupport hc hX hp hu) hk
  have h₂ : apart (verts C) (verts P) := fun _ h h' => hp.2.2.1 _ h' h
  obtain ⟨u,hu⟩ := cardPos (S:=outside (unionV (verts C) (verts P))) (by
    have := cardOutside (unionV (verts C) (verts P))
    rw [sizeDisjoint h₂,cardList hc.2.1,cardList hp.2.1] at this;omega)
  have h₃ : u∉C := fun h => hu (.inl h)
  have h₄ : u∉P := fun h => hu (.inr h)
  have hi : inside (neighbors G u) (into G (verts C) u) := by
    intro y hy
    refine ⟨?_,hy⟩
    apply Classical.byContradiction;intro h
    by_cases hz : y∈P
    · exact hs _ hz _ h₃ h₄ (adjSym hy)
    exact h₁ _ _ hu (fun h' => h'.elim h hz) hy
  exact ⟨_,h₃,h₄,Nat.le_trans (hd _) (cardMono hi)⟩

theorem Orbit.coverAt (h : Orbit G S C f) (hi : inside A (verts C))
    (hs : ∀ v, A v → ¬A (f v)) (he : C.length≤2*card A) (ha : a∈C) :
    A a ∨ A (f a) := by
  have hap : apart A (forward f A) := by rintro _ hv ⟨v,hv',rfl⟩;exact hs _ hv' hv
  have h₁ : inside (unionV A (forward f A)) (verts C) :=
    fun _ ht => ht.elim (hi _) (h.arcIn hi _)
  have h₂ : unionV A (forward f A) (f a) := by
    apply Classical.byContradiction;intro hn
    have hc := cardStrict h₁ (h.step ha) hn
    rw [sizeDisjoint hap,h.arcSize hi,cardList h.best.1.2.1] at hc;omega
  rcases h₂ with hh|⟨x,hx,he⟩
  · exact .inr hh
  have := h.inject (hi _ hx) ha he
  subst x;exact .inl hx

theorem lockedTwo (hx : S x) (hy : S y) (he : adj G x y) (hp : pinned G S x 2)
    (hu : S u) (hne : u≠x) : ¬adj G y u := by
  exact fun h => (by decide : ¬3≤2) (hp _ (path3 hx hy hu he h hne.symm) rfl)


theorem Orbit.adjacentTails (h : Orbit G (allV n) C f) (ha : a∈C)
    (hp : pathOn G (outside (verts C)) P) (hu : P.head?=some x) (hx : adj G x a)
    (ht : u∉C) (hv : u∉P) (he : adj G u (f a)) :
    hasPath G (allV n) (P.length+C.length+1) := by
  obtain ⟨R,hR,heq⟩ := h.top ha
  cases R with
  | nil => have := hR.best.1.1;simp at this
  | cons b R =>
    rw [hR.fromHead] at he
    have hh := reversedAtFirst hR.best.1
    have hl := kpJoin (pathWiden (pathReverse hp) (fun _ _ => trivial)) hh
      (List.getLast?_reverse.trans hu) rfl hx (by
        intro y hy hy'
        have hh : y ∈ a::b::R := by simpa only [verts,List.mem_cons,List.mem_reverse] using hy'
        exact hp.2.2.1 _ (List.mem_reverse.mp hy) (heq.mem_iff.mpr hh))
    have hv' : u∉P.reverse++a::(b::R).reverse := by
      have hh : u∉a::b::R := fun h => ht (heq.mem_iff.mpr h)
      simpa only [List.mem_append,List.mem_cons,List.mem_reverse,hv,false_or] using hh
    have h₀ := pathSnoc hl (y:=u) (x:=b) (by
      rw [List.getLast?_append,List.getLast?_cons_of_ne_nil (by simp),List.getLast?_reverse];rfl)
      (adjSym he) trivial hv'
    exact ⟨_,h₀,by simp [heq.length_eq];omega⟩

theorem sharedThree (hr : rep c G) (hc : cycleOn G (allV n) C) (ha : a∈C)
    (hp : pathOn G (outside (verts C)) P) (hu : P.head?=some x) (hx : adj G x a)
    (ht : u∉C) (hv : u∉P) (he : adj G u a) (hl : C.length=8) (hl' : P.length=3) :
    HasRainbowCopy c [5,7] := by
  obtain ⟨D,hD,hq⟩ := dcRotate hc ha
  have hd : pathOn G (allV n) D := kpRight (A:=[a]) (B:=D) (dcOpen hD).1 (by
    intro hh;subst D;have := hq.length_eq;simp at this;omega)
  have h₀ : pathOn G (allV n) [a,u] := path2 trivial trivial (adjSym he)
  have h₁ := kpJoin (pathWiden (pathReverse hp) (fun _ _ => trivial)) h₀
    (List.getLast?_reverse.trans hu) rfl hx (by
      intro y hy hy'
      have hh := List.mem_reverse.mp hy
      rcases List.mem_cons.mp hy' with rfl|hh'
      · exact hp.2.2.1 _ hh ha
      exact hv ((List.mem_singleton.mp hh') ▸ hh))
  have ht' : apart (verts (P.reverse++[a,u])) (verts D) := by
    intro y hy hy'
    have hh : y∈C := hq.mem_iff.mpr (List.mem_cons_of_mem _ hy')
    rcases List.mem_append.mp hy with h1|h1
    · exact hp.2.2.1 _ (List.mem_reverse.mp h1) hh
    rcases List.mem_cons.mp h1 with rfl|hh'
    · exact (List.nodup_cons.mp hD.2.1).1 hy'
    exact ht ((List.mem_singleton.mp hh') ▸ hh)
  have h₂ := hq.length_eq;simp at h₂
  exact groupPacking hr (I:=[5]) (J:=[7]) (List.Perm.refl _)
    (by decide) (by decide) ht' ⟨_,supportedPath h₁,rfl⟩ ⟨_,supportedPath hd,rfl⟩
    (by simp [hl']) (by simp;omega)

end
end MixedForest
