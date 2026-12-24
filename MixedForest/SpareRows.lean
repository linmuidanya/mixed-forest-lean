import MixedForest.ReducedBand

/-! # A saturated column set with spare rows -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Z : VSet n} {d : Nat}

/-- Each column of V has its own distinct mate in U. Rows of U have no choices
outside V. The set X of unused rows has at least the original surplus. -/
structure Mates (I : Fin n → VSet n) (U V X : VSet n) (f : Fin n → Fin n) : Prop where
  rows : inside X U
  closed : ∀ x, U x → inside (I x) V
  mate : ∀ v, V v → U (f v) ∧ I (f v) v
  inj : ∀ v w, V v → V w → f v=f w → v=w
  spare : ∀ x v, X x → V v → x≠f v

theorem saturateRows (I : Fin n → VSet n) (ha : ∀ x, A x → inside (I x) B)
    (hs : card B < card A) :
    ∃ U V X f, inside U A ∧ inside V B ∧ card A≤card B+card X ∧ Mates I U V X f := by
  let att (k : Nat) := ∃ U V, inside U A ∧ inside V B ∧
    (∀ x, U x → inside (I x) V) ∧ k+card V=card U
  have hv := cardOutside A
  obtain ⟨m,⟨U,V,hU,hV,hC,hm⟩,hmax⟩ := attain att n
    ⟨card A-card B,A,B,fun _ h => h,fun _ h => h,ha,by omega⟩ (by
      rintro i ⟨U,V,hU,_,_,hm⟩;have := cardMono hU;omega)
  have he := hmax (card A-card B) ⟨A,B,fun _ h => h,fun _ h => h,ha,by omega⟩
  let choice := fun v x => U x ∧ I x v
  have hb (T) (ht : inside T V) : card T ≤ card (hallChoices choice T) := by
    let D := hallChoices choice T
    have hh : ∀ x, diffV U D x → inside (I x) (diffV V T) := by
      intro x hx y hy
      exact ⟨hC _ hx.1 _ hy,fun h => hx.2 ⟨y,h,hx.1,hy⟩⟩
    have hu := cardAfter U D
    have hv := cardSubtract ht
    apply Nat.le_of_not_gt;intro h
    change card D<card T at h
    have := hmax (card (diffV U D)-card (diffV V T))
      ⟨_,_,fun _ h => hU _ h.1,fun _ h => hV _ h.1,hh,by omega⟩
    omega
  obtain ⟨z,_⟩ := cardPos (S:=U) (by omega)
  obtain ⟨f,hf,hj⟩ := hallSubset z (card V) V choice (Nat.le_refl _) hb
  let Y : VSet n := fun x => ∃ v, V v ∧ f v = x
  have hy : card Y ≤ card V := by
    have hl : (vertices Y).length ≤ ((vertices V).map f).length := by
      apply lenSubset (distinctVertices _)
      intro x hx
      obtain ⟨v,hv,he⟩ := vertexMem.mp hx
      exact List.mem_map.mpr ⟨v,vertexMem.mpr hv,he⟩
    rwa [List.length_map] at hl
  refine ⟨U,V,diffV U Y,f,hU,hV,by have := cardAfter U Y;omega,
    diff_in U Y,hC,hf,hj,?_⟩
  intro x v hx hv h
  exact hx.2 ⟨v,hv,h.symm⟩

theorem intoRemove (G : Graph n) (A : VSet n) (x y : Fin n) :
    card (into G A x)≤card (into G (without A y) x)+1 := by
  by_cases h : into G A x y
  · have he : into G (without A y) x=without (into G A x) y := by
      funext v;apply propext;unfold into without;grind
    rw [he,removeOneCard h];exact Nat.le_refl _
  have hs : inside (into G A x) (into G (without A y) x) := by
    intro v hv;exact ⟨⟨hv.1,fun he => h (he ▸ hv)⟩,hv.2⟩
  exact Nat.le_succ_of_le (cardMono hs)

def CanStart (G : Graph n) (A B : VSet n) (f : Fin n → Fin n) (x : Fin n) : Prop :=
  A x ∧ (∀ v, B v → x≠f v) ∧ (∀ v, B v → A (f v) ∧ adj G v (f v)) ∧
    ∀ v w, B v → B w → f v=f w → v=w

/-- A directed alternating prefix can be grown from an unmatched row. Each
step removes exactly one column and one row before the final row. -/
theorem growAlternating (k : Nat) (G : Graph n) (A B : VSet n) (f : Fin n → Fin n)
    (x : Fin n) (hs : apart A B) (ha : CanStart G A B f x)
    (hd : k≤card (into G B x))
    (hr : ∀ v, B v → k≤card (into G B (f v))) :
    ∃ P U V, pathOn G (unionV A B) P ∧ P.head?=some x ∧ P.length=2*k+1 ∧
      inside U A ∧ inside V B ∧ card U+k+1=card A ∧ card V+k=card B ∧
      apart (verts P) (unionV U V) := by
  induction k generalizing A B x with
  | zero =>
    refine ⟨[x],without A x,B,?_,rfl,rfl,fun _ h => h.1,fun _ h => h,?_,by simp,?_⟩
    · refine ⟨by simp,by simp,?_,?_⟩
      · intro v hv
        have h : v=x := List.mem_singleton.mp hv
        subst v;exact .inl ha.1
      intro e he
      simp [pathGraph,onEdges,pathEdges] at he
    · simpa using removeOneCard ha.1
    intro y hy hv
    have : y=x := List.mem_singleton.mp hy;subst y
    exact hv.elim (fun h => h.2 rfl) (hs _ ha.1)
  | succ k ih =>
    obtain ⟨v,hv,hx⟩ := cardPos (S:=into G B x) (by omega)
    have h₁ : CanStart G (without A x) (without B v) f (f v) := by
      refine ⟨⟨(ha.2.2.1 _ hv).1,(ha.2.1 _ hv).symm⟩,?_,?_,?_⟩
      · intro w hw h;exact hw.2 (ha.2.2.2 _ _ hv hw.1 h).symm
      · intro w hw
        exact ⟨⟨(ha.2.2.1 _ hw.1).1,(ha.2.1 _ hw.1).symm⟩,(ha.2.2.1 _ hw.1).2⟩
      exact fun i j hi hj => ha.2.2.2 i j hi.1 hj.1
    have h₂ (u) (hu : B u) : k≤card (into G (without B v) (f u)) := by
      have := hr u hu;have := intoRemove G B (f u) v;omega
    obtain ⟨P,U,V,hP,hh,hl,hU,hV,hu,hv',he⟩ := ih _ _ _ (fun i hi hj => hs _ hi.1 hj.1)
      h₁ (by have := h₂ v hv;omega) (fun _ h => h₂ _ h.1)
    have hq : inside (unionV (without A x) (without B v)) (unionV A B) :=
      fun _ h => h.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have hvP : v∉P := fun h => (hP.2.2.1 v h).elim (fun h => hs _ h.1 hv) (fun h => h.2 rfl)
    have hxP : x∉P := fun h => (hP.2.2.1 x h).elim (fun h => h.2 rfl) (fun h => hs _ ha.1 h.1)
    have hvx := pathPrepend (pathWiden hP hq) hh (ha.2.2.1 _ hv).2 (.inr hv) hvP
    have hxp := pathPrepend hvx (by simp) hx (.inl ha.1) (by simp [adjNe hx,hxP])
    refine ⟨x::v::P,U,V,hxp,rfl,by simp;omega,fun _ h => (hU _ h).1,fun _ h => (hV _ h).1,
      by have := removeOneCard ha.1;omega,by have := removeOneCard hv;omega,?_⟩
    intro w hw h
    rcases List.mem_cons.mp hw with rfl|hw
    · exact h.elim (fun h => (hU _ h).2 rfl) (fun h => hs _ ha.1 (hV _ h).1)
    rcases List.mem_cons.mp hw with rfl|hw
    · exact h.elim (fun h => hs _ (hU _ h).1 hv) (fun h => (hV _ h).2 rfl)
    exact he w hw h



theorem alternatingPath (hs : apart A B) (hi : inside V B) {f : Fin n → Fin n}
    (ha : CanStart G A V f x)
    (hd : k≤card (into G V x)) (hr : ∀ v, V v → k≤card (into G V (f v))) :
    ∃ P U W, pathOn G (unionV A B) P ∧ P.head?=some x ∧ P.length=2*k+1 ∧
      inside U A ∧ inside W B ∧ card U+k+1=card A ∧ card W+k=card B ∧
      apart (verts P) (unionV U W) := by
  obtain ⟨P,U,Y,hP,hx,hl,hU,hY,hu,hy,he⟩ := growAlternating k G A V f x
    (fun x hx hv => hs _ hx (hi x hv)) ha hd hr
  let W := diffV B (diffV V Y)
  have hq : inside (unionV A V) (unionV A B) :=
    fun _ h => h.elim Or.inl (fun h => .inr (hi _ h))
  have hw := cardSubtract (S:=B) (A:=diffV V Y) (fun _ h => hi _ h.1)
  refine ⟨P,U,W,pathWiden hP hq,hx,hl,hU,diff_in _ _,hu,by unfold W;have := cardSubtract hY;omega,?_⟩
  rintro v hv (hu|hw)
  · exact he _ hv (.inl hu)
  rcases hP.2.2.1 _ hv with ha|hb
  · exact hs _ ha hw.1
  exact hw.2 ⟨hb,fun h => he _ hv (.inr h)⟩

theorem rowPath (hs : apart A B) (hg : card B<card A)
    (hd : ∀ x, A x → k≤card (into G B x)) :
    ∃ P U W, pathOn G (unionV A B) P ∧ P.length=2*k+1 ∧
      inside U A ∧ inside W B ∧ card U+k+1=card A ∧ card W+k=card B ∧
      apart (verts P) (unionV U W) := by
  obtain ⟨U,V,X,f,hU,hV,hX,hm⟩ := saturateRows (into G B) (fun _ _ _ h => h.1) hg
  obtain ⟨x,hx⟩ := cardPos (S:=X) (by omega)
  have he (y) (hy : U y) : k≤card (into G V y) :=
    Nat.le_trans (hd _ (hU _ hy)) (cardMono (fun v hv => ⟨hm.closed _ hy v hv,hv.2⟩))
  have ha : CanStart G A V f x :=
    ⟨hU _ (hm.rows _ hx),(fun v => hm.spare x v hx),fun v hv => ⟨hU _ (hm.mate _ hv).1,
      adjSym (hm.mate _ hv).2.2⟩,hm.inj⟩
  obtain ⟨P,Y,Z,hP,_,hl,hr⟩ := alternatingPath hs hV ha (he _ (hm.rows _ hx))
    (fun _ h => he _ (hm.mate _ h).1)
  exact ⟨P,Y,Z,hP,hl,hr⟩

theorem rowRemaining (hi : inside V B) (hd : k+t ≤ card (into G B x))
    (hc : card V+k = card B) : t ≤ card (into G V x) := by
  have h' := cardSubtract hi
  have hh := cardAfter (into G B x) (diffV B V)
  have hm := cardMono (show inside (diffV (into G B x) (diffV B V)) (into G V x) from by
    intro y hy;exact ⟨Classical.byContradiction fun h => hy.2 ⟨hy.1.1,h⟩,hy.1.2⟩)
  omega

theorem packTail {P : WalkList n} (hp : pathOn G S P) (hl : P.length=k)
    (hq : Packs G T F) (he : apart (verts P) T) (hi : inside T S) :
    Packs G S (k::F) := by
  have h1 : pathOn G (verts P) P := ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩
  exact (Packs.cons h1 hl hq he).mono (fun _ h => h.elim (hp.2.2.1 _) (hi _))

theorem alternateOdds (hs : apart A B) (hg : card B + F.length ≤ card A)
    (ho : ∀ i∈F, i%2=1) (hd : ∀ x, A x → matchingBudget F ≤ card (into G B x)) :
    Packs G (unionV A B) F := by
  induction F generalizing A B with
  | nil => exact ⟨[],by simp [IsCopy],by simp [inside,verts],by simp⟩
  | cons i F ih =>
    have hi := ho i (by simp)
    rw [List.length_cons] at hg
    simp only [matchingBudget] at hd
    obtain ⟨P,U,V,hP,hl,hU,hV,hu,hv,he⟩ := rowPath (k:=i/2) (G:=G) hs (by omega)
      (fun x hx => by have := hd x hx;omega)
    exact packTail hP (by omega)
      (ih (A:=U) (B:=V) (fun _ ha hb => hs _ (hU _ ha) (hV _ hb)) (by omega)
        (fun i h => ho i (by simp [h])) (fun x hx => rowRemaining hV (hd x (hU _ hx)) hv)) he
      (fun _ h => h.elim (fun h => .inl (hU _ h)) (fun h => .inr (hV _ h)))

end
end MixedForest
