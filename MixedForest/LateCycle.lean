import MixedForest.TwoCuts

/-! # The 2-connected case of forward propagation -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P C : WalkList n} {d N q₀ : Nat} {f : Fin n → Fin n}

theorem pathTerm.endDegree (hp : pathOn G S P)
    (hx : P.head?=some x) (hy : P.getLast?=some y) (hm : pinned G S x P.length) :
    degreeIn G S y ≤ degreeIn G (verts P) y := by
  apply cardMono
  intro v hv
  obtain ⟨he,_,hh⟩ := indAdj.mp hv
  apply indAdj.mpr
  refine ⟨he,List.mem_of_getLast? hy,?_⟩
  apply Classical.byContradiction;intro hn
  have h := hm _ (pathSnoc hp hy he hh hn) (by simp [List.head?_append,hx])
  simp at h;omega

theorem maximumCycle (hc : cycleOn G S C) :
    ∃ P, longestCycle G S P ∧ C.length≤P.length := by
  let A (i : Nat) := ∃ P, cycleOn G S P ∧ P.length = i
  have hb : ∀ i, A i → i ≤ card S := by
    rintro _ ⟨Q,hq,rfl⟩
    rw [←cardList hq.2.1]
    exact cardMono hq.2.2.1
  obtain ⟨i,⟨Q,hq,hl⟩,ht⟩ := attain A _ ⟨_,C,hc,rfl⟩ hb
  subst i
  exact ⟨Q,⟨hq,fun R hr => ht _ ⟨R,hr,rfl⟩⟩,ht _ ⟨C,hc,rfl⟩⟩

theorem circumferenceMin (hc : twoConnected G S) (hd : 1≤d)
    (hs : 2*d ≤ card S)
    (hm : ∀ x, S x → d ≤ degreeIn G S x) :
    ∃ P, longestCycle G S P ∧ 2*d≤P.length := by
  obtain ⟨x,hx⟩ := hc.2.1.1
  obtain ⟨u,v,l,hp,hl⟩ := longestEnds G hx
  have hu := hm u hp.flip.mem
  have hv := hm v hp.mem
  have hne := hp.ne (by have := hp.degree (hl.fixed _);omega)
  have hh : 2*d≤l := Nat.le_of_not_gt fun h => by
    have := sumOrSpans hc.2.1 hp hl (by omega);omega
  obtain ⟨P,hP,hx,hy,rfl⟩ := hp
  have h₁ := pathTerm.endDegree hP hx hy (hl.fixed _)
  have h₂ := pathTerm.endDegree (pathReverse hP) (List.head?_reverse.trans hy)
    (List.getLast?_reverse.trans hx) (by rw [List.length_reverse];exact hl.fixed _)
  rw [show verts P.reverse=verts P by funext z;apply propext;exact List.mem_reverse] at h₂
  obtain ⟨D,hD,hL⟩ := kopylovPathCycle hc hP hx hy hne
  obtain ⟨Q,hQ,hq⟩ := maximumCycle hD
  exact ⟨Q,hQ,by omega⟩

theorem connectedCycleRoom (hg : connected G (allV n)) (hc : cycleOn G (allV n) C)
    (hn : N≤n) (h₀ : 0<N) (hp : ¬hasPath G (allV n) N) :
    C.length+2≤N := by
  have h₁ := dcOpen hc
  have hl : C.length<N := Nat.lt_of_not_ge fun h => hp (pathLengthDown h₁.1 h₀ h)
  obtain ⟨x,hx⟩ := cardPos (S:=outside (verts C)) (by
    have := cardOutside (verts C);rw [cardList hc.2.1] at this;omega)
  obtain ⟨A,hA,hm⟩ := componentAt G hx
  obtain ⟨v,hv,he⟩ := partTouches hg (by rw [cardList hc.2.1];have := hc.1;omega) hA
  have hP : pathTerm G (outside (verts C)) v 1 v := ⟨_,singletonOn (hA.1 _ hv),rfl,rfl,rfl⟩
  obtain ⟨P,hP,hq⟩ := cycleAppend hc he hP
  exact Nat.le_of_not_gt fun h => hp (pathLengthDown hP h₀ (by omega))

theorem Orbit.largeIndependent (h : Orbit G (allV n) C f)
    (hi : noCross G (outside (verts C)) (outside (verts C)))
    (hd : ∀ x, d≤deg G x) (hl : 4≤C.length) (hu : C.length+1 < 3*d)
    (hn : C.length<n) :
    ∃ A, noCross G A A ∧ n+d≤card A+C.length := by
  let W := outside (verts C)
  have hh := cardOutside (verts C)
  rw [cardList h.best.1.2.1] at hh
  change C.length+card W=n at hh
  have hm (x) (hx : W x) : d≤card (into G (verts C) x) := by
    rw [intoOutside G hx hi];exact hd _
  obtain ⟨x,hx⟩ := cardPos (S:=W) (by omega)
  let I := forward f (into G (verts C) x)
  have hc := h.noSuccessor (x:=x) trivial hx
  have hK : inside I (verts C) := h.arcIn (fun _ h => h.1)
  have he : apart W I := fun _ hw hi => hw (hK _ hi)
  have ha : noCross G W I := by
    rintro y _ hy ⟨a,ha,rfl⟩ he
    have := h.touchCost trivial hx trivial hy hl ha he
    have := hm _ hx
    have := hm _ hy
    omega
  refine ⟨unionV W I,?_,?_⟩
  · rintro u v (hu|hu) (hv|hv) he
    · exact hi u v hu hv he
    · exact ha u v hu hv he
    · exact ha v u hv hu (adjSym he)
    exact hc u v hu hv he
  rw [sizeDisjoint he]
  have hI : card I=card (into G (verts C) x) := h.arcSize (fun _ h => h.1)
  have := hm _ hx;omega

theorem soleMinimum (hr : rep c G) (ha : ¬HasRainbowCopy c F)
    (hk : antiRamsey (n-1) F + d ≤ UsesColors c) (x : Fin n) :
    d ≤ deg G x := by
  have hh := solePrice hr ha x
  have hi : inside (soleNeighbors c G x) (neighbors G x) := fun _ h => h.1
  have hc := cardMono hi
  change d≤card (neighbors G x)
  omega

theorem laterTwoConnected (hr : rep c G) (hf : IsMixed F)
    (hk : antiRamsey (n-1) F + d ≤ UsesColors c)
    (hd : d+1=matchingBudget F) (hb : 2*oddCount F+1≤d)
    (hh : oddCount F+3≤d) (hn : 2*d+3*oddCount F+2≤n)
    (hc : twoConnected G (allV n)) : HasRainbowCopy c F := by
  apply Classical.byContradiction;intro ha
  have hN := sum_eq_twice_budget_add_oddCount F
  have hs : F.sum=2*d+oddCount F+2 := by omega
  have hp : ¬hasPath G (allV n) F.sum := fun hp =>
    ha ((Packs.fromLong hp (by omega) (Nat.le_refl _)).rainbowCopy hr)
  have hm := soleMinimum hr ha hk
  obtain ⟨C,hC,hl⟩ := circumferenceMin hc (by omega : 1≤d)
    (by rw [cardAll];omega) (fun x _ => by rw [ambientDegree];exact hm x)
  obtain ⟨f,h⟩ := oriented hC
  have hu := connectedCycleRoom hc.2.1 hC.1 (by omega) (by omega) hp
  have hi := h.outsideIndependent hc.2.1 hm hl hs hb hh hp
  obtain ⟨A,hA,he⟩ := h.largeIndependent hi hm (by omega) (by omega) (by omega)
  exact ha (exclusiveRows hr hf (by omega) hA (by omega))

end
end MixedForest
