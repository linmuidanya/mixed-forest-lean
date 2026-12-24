import MixedForest.Equalize

/-! # Choosing ordinary ends by path rotations -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q : WalkList n} {l : Nat}

def pathTerm (G : Graph n) (S : VSet n) (x : Fin n) (l : Nat) : VSet n :=
  fun y => ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ P.length=l

def pinned (G : Graph n) (S : VSet n) (x : Fin n) (l : Nat) : Prop :=
  ∀ P, pathOn G S P → P.head? = some x → P.length ≤ l

theorem getPinned (G : Graph n) (hx : S x) :
    ∃ y l, pathTerm G S x l y ∧ pinned G S x l := by
  let H (i : Nat) := ∃ y, pathTerm G S x i y
  have hx' : H 1 := ⟨_,[x],pathSingleton _ hx,rfl,rfl,rfl⟩
  obtain ⟨l,⟨y,hp⟩,hm⟩ := attain H n ⟨1,hx'⟩ (by
    rintro i ⟨v,P,hp,_,_,rfl⟩
    rw [←cardList hp.2.1]
    exact cardLe _)
  exact ⟨y,l,hp,fun P h hh => hm _ ⟨_,P,h,hh,List.getLast?_eq_some_getLast h.1,rfl⟩⟩

theorem hitsBound (D : VSet n) (hd : P.Nodup) :
    P.length ≤ hits (outside D) P + card D := by
  have he : hits D P + hits (outside D) P = P.length := by
    clear hd
    induction P with
    | nil => rfl
    | cons a P ih =>
      by_cases h : D a <;> simp [hits,outside,h] at * <;> omega
  have hu : hits D P ≤ card D := by
    apply lenSubset (hd.sublist (List.filter_sublist (p:=fun x => decide (D x))))
      (r:=vertices D)
    intro x hx
    exact vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
  omega

theorem pinnedHits (hp : pathOn G S P) (hh : P.head?=some x) (hl : P.getLast?=some y)
    (hm : pinned G S x P.length) :
    degreeIn G S y ≤ hits (neighbors G y) P.dropLast := by
  apply lenSubset (distinctVertices (neighbors (induced G S) y))
  intro v hv
  have h := indAdj.mp (vertexMem.mp hv)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h.1⟩
  have hv' : v ∈ P := by
    apply Classical.byContradiction
    intro hn
    have h' := hm _ (pathSnoc hp hl h.1 h.2.2 hn) (by
      rw [List.head?_append,hh];rfl)
    simp at h'
    omega
  obtain ⟨Q,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  simp at hv' ⊢
  exact hv'.resolve_right (adjNe h.1).symm

theorem rotateTo (hp : pathOn G S P) (hh : P.head?=some x) (hl : P.getLast?=some y)
    (hm : pinned G S x P.length) (ht : P.length ≤ hits T P.tail + degreeIn G S y) :
    ∃ z, T z ∧ pathTerm G S x P.length z := by
  have hh' := pinnedHits hp hh hl hm
  obtain ⟨U,V,i,j,h,h1,h2,hi,hj⟩ := jointIndex T (neighbors G y) P (by omega) hp.1
  subst P
  have hd := (List.nodup_append.mp hp.2.1).2.1
  have hg := linkSplit (G:=G) (P:=U) (Q:=V) hp.2.2.2
  have hu : U.head? = some x := by
    cases U <;> first | exact hh | simp at h1
  have hv : V.getLast? = some y := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h2
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : j::t ≠ [])] at hl
    rw [List.getLast?_eq_some_getLast (by simp : j::t ≠ [])]
    exact hl
  have he := List.Perm.append_left U (List.reverse_perm V).symm
  have hq := linkJoin hg.1 (linkReverse hg.2 hd) h1
    (by rw [List.head?_reverse,hv]) (adjSym hi)
  exact ⟨j,hj,_,⟨by simp [show U≠[] by intro h;rw [h] at h1;contradiction],
    he.nodup hp.2.1,fun _ h => hp.2.2.1 _ (he.mem_iff.mpr h),hq⟩,
    by simp [List.head?_append,hu],
    by simp [List.getLast?_append,List.getLast?_reverse,h2],he.length_eq.symm⟩

theorem pathTerm.count (hy : pathTerm G S x l y) (hm : pinned G S x l) :
    degreeIn G S y ≤ card (pathTerm G S x l) := by
  obtain ⟨P,hp,hh,hl,rfl⟩ := hy
  have he := hitsBound (pathTerm G S x P.length) (hp.2.1.sublist (List.tail_sublist P))
  rw [List.length_tail] at he
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨z,hz,hq⟩ := rotateTo (T:=outside (pathTerm G S x P.length)) hp hh hl hm (by omega)
  exact hz hq


def maximumLength (G : Graph n) (S : VSet n) (l : Nat) : Prop :=
  ∀ P, pathOn G S P → P.length ≤ l

theorem maximumLength.fixed (h : maximumLength G S l) (x : Fin n) :
    pinned G S x l := fun P hp _ => h P hp

theorem longestEnds (G : Graph n) (hx : S x) :
    ∃ x y l, pathTerm G S x l y ∧ maximumLength G S l := by
  obtain ⟨P,hp,hl⟩ := getLongest G hx
  exact ⟨_,_,_,⟨_,hp,List.head?_eq_some_head hp.1,List.getLast?_eq_some_getLast hp.1,rfl⟩,hl⟩

theorem pathTerm.ne (hy : pathTerm G S x l y) (hl : 2 ≤ l) : x ≠ y := by
  obtain ⟨P,hp,ha,hb,rfl⟩ := hy
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp ha
  cases Q with
  | nil => simp at hl
  | cons a Q =>
    have hb' : (a::Q).getLast? = some y := hb
    exact fun h => (List.nodup_cons.mp hp.2.1).1 (h.symm ▸ List.mem_of_getLast? hb')

theorem pathTerm.flip (h : pathTerm G S x l y) : pathTerm G S y l x := by
  obtain ⟨P,hp,hx,hy,rfl⟩ := h
  exact ⟨_,pathReverse hp,by rw [List.head?_reverse,hy],
    by rw [List.getLast?_reverse,hx],List.length_reverse⟩

theorem pathTerm.mem (h : pathTerm G S x l y) : S y := by
  obtain ⟨P,hp,_,hy,_⟩ := h
  exact hp.2.2.1 _ (List.mem_of_getLast? hy)

theorem pathTerm.degree (h : pathTerm G S x l y) (hm : pinned G S x l) :
    degreeIn G S y+1 ≤ l := by
  obtain ⟨P,hp,hx,hy,rfl⟩ := h
  have he := pinnedHits hp hx hy hm
  have hl : hits (neighbors G y) P.dropLast ≤ P.dropLast.length := List.length_filter_le _ _
  rw [List.length_dropLast] at hl
  have := List.length_pos_iff.mpr hp.1
  omega

theorem pathTerm.copyLen (h : pathTerm G S x l y) (hm : 0 < k) (hl : k ≤ l) :
    hasPath G S k := by
  obtain ⟨P,hp,_,_,rfl⟩ := h
  exact pathLengthDown hp hm hl

theorem sumOrSpans (hc : connected G S) (h : pathTerm G S x l y)
    (hm : maximumLength G S l) (hl : l < card S) :
    degreeIn G S x + degreeIn G S y < l := by
  obtain ⟨P,hp,hx,hy,rfl⟩ := h
  have h1 : degreeIn G S x ≤ hits (neighbors G x) P.tail := by
    apply lenSubset (distinctVertices (neighbors (induced G S) x))
    intro v hv
    have he := indAdj.mp (vertexMem.mp hv)
    refine List.mem_filter.mpr ⟨?_,decide_eq_true he.1⟩
    have hv' : v ∈ P := by
      apply Classical.byContradiction
      intro hn
      have h' := hm _ (pathPrepend hp hx (adjSym he.1) he.2.2 hn)
      simp at h'; omega
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hx
    exact (List.mem_cons.mp hv').resolve_left (adjNe he.1).symm
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨z,hz,Q,hq,hQ,hQ',hl'⟩ :=
    rotateTo (T:=neighbors G x) hp hx hy (hm.fixed x) (by omega)
  have ht := longestSpans hc (P:=Q) ⟨hq,fun P hP => hl'.symm ▸ hm _ hP⟩ hQ hQ' (adjSym hz)
  omega


theorem pathTerm.escape (ht : pathTerm G S x l y) (hm : pinned G S x l)
    (he : ∀ v, S v → T v → card T ≤ degreeIn G S v)
    (hx : T x ∧ 2 ≤ l ∨ ∃ a, T a ∧ (S a → card T < degreeIn G S a)) :
    ∃ z, pathTerm G S x l z ∧ ¬T z := by
  apply Classical.byContradiction
  intro hn
  have hi : inside (pathTerm G S x l) T := fun _ h =>
    Classical.byContradiction (fun h' => hn ⟨_,h,h'⟩)
  have h1 := ht.count hm
  have h2 := he _ ht.mem (hi _ ht)
  have h3 := cardMono hi
  have hEq := eqOfCard hi (by omega)
  rcases hx with h|⟨z,hz,h'⟩
  · have hx' : pathTerm G S x l x := hEq.symm ▸ h.1
    exact hx'.ne h.2 rfl
  have hz' : pathTerm G S x l z := hEq.symm ▸ hz
  have := h' hz'.mem
  have := hz'.count hm
  omega

theorem pathTerm.escapeStrict (ht : pathTerm G S x l y) (hm : pinned G S x l)
    (he : ∀ v, S v → T v → card T < degreeIn G S v) :
    ∃ z, pathTerm G S x l z ∧ ¬T z := by
  by_cases hy : T y
  · exact ht.escape hm (fun _ h e => Nat.le_of_lt (he _ h e)) (.inr ⟨y,hy,fun h => he _ h hy⟩)
  exact ⟨y,ht,hy⟩

theorem pathTerm.extend (ht : pathTerm G S x l y) (hd : degreeIn G S y < deg G y) :
    hasPath G (allV n) (l+1) := by
  obtain ⟨P,hp,_,hl,rfl⟩ := ht
  have hy := hp.2.2.1 _ (List.mem_of_getLast? hl)
  obtain ⟨z,ha,hn⟩ : ∃ z, adj G y z ∧ ¬ S z := by
    apply Classical.byContradiction
    intro h
    apply Nat.not_le_of_gt hd
    exact cardMono (fun z he => indAdj.mpr ⟨he,hy,
      Classical.byContradiction fun hn => h ⟨z,he,hn⟩⟩)
  exact ⟨_,pathSnoc (pathWiden hp (T:=allV n) (fun _ _ => trivial)) hl ha
    trivial (fun h => hn (hp.2.2.1 _ h)),by simp⟩

theorem noLongerEnd {N : Nat} (hno : ¬hasPath G (allV n) N) (ht : pathTerm G S x l y)
    (hl : l+1=N) : deg G y ≤ degreeIn G S y :=
  Nat.le_of_not_gt fun h => hno (hl ▸ ht.extend h)


theorem componentDegree (hc : component G S B) (hx : B x) :
    degreeIn G B x = degreeIn G S x := by
  have he : neighbors (induced G B) x=neighbors (induced G S) x := by
    funext v
    apply propext
    unfold neighbors
    rw [indAdj,indAdj]
    exact ⟨fun h => ⟨h.1,hc.1 _ hx,hc.1 _ h.2.2⟩,
      fun h => ⟨h.1,hx,hc.2.2 _ _ hx h.2.2 h.1⟩⟩
  exact congrArg card he

theorem regularEnds (hx : S x)
    (he : ∀ v, S v → T v → card T < degreeIn G S v) :
    ∃ x y l, pathTerm G S x l y ∧ maximumLength G S l ∧ ¬T x ∧ ¬T y := by
  obtain ⟨a,b,l,ha,hm⟩ := longestEnds G hx
  obtain ⟨z,hz,hz'⟩ := ha.escapeStrict (hm.fixed _) he
  obtain ⟨w,hw,hw'⟩ := hz.flip.escapeStrict (hm.fixed _) he
  exact ⟨z,w,l,hw,hm,hz',hw'⟩

theorem longComponent {N d : Nat} (hh : 0 < N) (hc : connected G S)
    (hs : N ≤ card S) (h1 : N ≤ 2*d+2)
    (he : ∀ v, S v → T v → card T < degreeIn G S v)
    (hd : ∀ v, S v → ¬T v → d ≤ degreeIn G S v ∧
      (N=2*d+2 → d < deg G v)) : hasPath G (allV n) N := by
  obtain ⟨a,ha⟩ := hc.1
  obtain ⟨x,y,l,ht,hm,hx,hy⟩ := regularEnds ha he
  by_cases hl : N ≤ l
  · obtain ⟨P,hp,he'⟩ := ht.copyLen hh hl
    exact ⟨P,pathWiden hp (fun _ _ => trivial),he'⟩
  have h3 := sumOrSpans hc ht hm (by omega)
  have h4 := hd _ ht.flip.mem hx
  have h5 := hd _ ht.mem hy
  have h6 := h5.2 (by omega)
  rw [show N=l+1 by omega]
  exact ht.extend (by omega)

end
end MixedForest
