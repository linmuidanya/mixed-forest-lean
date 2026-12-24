import MixedForest.LastRim

/-! # The two-successor degree sum and the reverse rotation -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


theorem permSupport (hp : C.Perm P) : verts C=verts P :=
  funext fun _ => propext hp.mem_iff

theorem Orbit.back (h : Orbit G S C f) :
    ∃ P g, Orbit G S P g ∧ C.Perm P ∧
      (∀ x∈C, g (f x)=x) ∧ (∀ x∈C, f (g x)=x) := by
  have hN := h.best.1.1
  obtain ⟨g,hg⟩ := nodupAssign ((shiftPerm C).nodup h.best.1.2.1) (shiftPerm C).length_eq.symm
  have h₁ : ∀ x∈C, g (f x)=x := by
    have hm : C.map (g ∘ f) = C.map id := by rw [←List.map_map,h.next,hg,List.map_id]
    exact List.map_inj_left.mp hm
  have h₂ : ∀ x∈C, f (g x)=x := by
    have hm : (shift C).map (f ∘ g) = (shift C).map id := by
      rw [←List.map_map,hg,h.next,List.map_id]
    exact fun _ hx => List.map_inj_left.mp hm _ ((shiftPerm C).mem_iff.mp hx)
  have hc : cycleOn G S C.reverse := by
    obtain ⟨hp,he⟩ := dcOpen h.best.1
    exact kpClose (pathReverse hp) (List.head?_reverse.trans (List.getLast?_eq_some_getLast hp.1))
      (List.getLast?_reverse.trans (List.head?_eq_some_head hp.1))
      (adjSym (he _ _ (List.head?_eq_some_head hp.1) (List.getLast?_eq_some_getLast hp.1)))
      (by simpa using hN)
  refine ⟨(shift C).reverse,g,⟨⟨?_,?_⟩,?_⟩,
    (shiftPerm C).trans (List.reverse_perm _).symm,h₁,h₂⟩
  · cases C with
    | nil => simp at hN
    | cons x C =>
      rw [List.reverse_cons] at hc
      simpa [shift] using spinCycle (L:=C.reverse) (R₁:=[x]) hc
  · intro Q hq
    rw [List.length_reverse,←(shiftPerm C).length_eq]
    exact h.best.2 Q hq
  rw [List.map_reverse,hg]
  cases C <;> simp [shift]

theorem hitsInto (h : inside S (verts P)) :
    card (into G S x) ≤ hits (neighbors G x) P := by
  apply lenSubset (distinctVertices (into G S x))
  intro v hv
  have he := vertexMem.mp hv
  exact List.mem_filter.mpr ⟨h _ he.1,decide_eq_true he.2⟩

theorem Orbit.pairSum (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hi : forward f (into G (verts C) x) i)
    (hj : forward f (into G (verts C) x) j) (hne : i≠j) :
    card (into G (verts C) i) + card (into G (verts C) j) ≤ C.length := by
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨b,hb,rfl⟩ := hj
  obtain ⟨P,Q,hu,_⟩ := h.cuts ha hb (fun hh => hne (by rw [hh]))
  have hs := hu.join h.best.1.2.1 hx ho
  have hl : ((P++[x])++Q.reverse).length=C.length+1 := by
    rw [hu.perm.length_eq]
    simp;omega
  have ht : inside (verts C) (verts ((P++[x])++Q.reverse)) := by
    intro z hz
    have := hu.perm.mem_iff.mp hz
    simp [verts] at this ⊢
    grind
  apply Nat.le_of_not_gt;intro hn
  have ha' := hitsInto (G:=G) (x:=f a) ht
  have hb' := hitsInto (G:=G) (x:=f b) ht
  obtain ⟨U,hU,he⟩ := closeHits hs (x:=f a) (y:=f b)
    (by simp [List.head?_append,hu.left])
    (by rw [List.getLast?_append,List.getLast?_reverse,hu.right];rfl)
    (by have := h.best.1.1;omega) (by omega)
  have := h.best.2 _ hU
  omega


/-- Exchange a cycle vertex for an exterior vertex seeing its two flanks. -/
theorem Orbit.displaceSteps (h : Orbit G S C f) (hi : i∈C) (hy : S y) (ho : y∉C)
    (ha : adj G y i) (hb : adj G y (f (f i))) :
    ∃ P, longestCycle G S P ∧ P.length=C.length ∧
       verts P=plusRoot (without (verts C) (f i)) y ∧
       ∃ g, Orbit G S P g ∧ ∀ j∈C, j≠i → j≠f i → f j=g j := by
  obtain ⟨T,ht,he⟩ := h.top hi
  have hlen := ht.best.1.1
  obtain ⟨a,b,R,hT⟩ : ∃ a b R, T=a::b::R := by
    cases T with
    | nil => simp at hlen
    | cons a T =>
      cases T with
      | nil => simp at hlen
      | cons b R => exact ⟨_,_,_,rfl⟩
  subst T
  have h₁ := ht.fromHead
  have h₂ : f a=b := ht.insideStep (L:=[i])
  rw [h₁,h₂] at hb
  have hn := ht.best.1.2.1
  have hp := (dcOpen ht.best.1).1
  have hr := (headAdj (headAdj hp).2).2
  have hm : y∉i::a::b::R := fun hm => ho (he.mem_iff.mpr hm)
  have hx := pathPrepend hr rfl hb hy
    (fun hh => hm (List.mem_cons_of_mem i (List.mem_cons_of_mem a hh)))
  have hP := pathPrepend hx rfl (adjSym ha) (hp.2.2.1 i (List.mem_cons_self ..)) (by
    simp only [List.nodup_cons] at hn
    simp only [List.mem_cons] at hm hn ⊢
    grind)
  have hL : (i::y::b::R).length=C.length := by rw [he.length_eq];rfl
  have hc : cycleOn G S (i::y::b::R) := by
    apply kpClose hP (u:=i) (v:=(i::a::b::R).getLast hp.1) rfl _ _ (by simp)
    · simp only [List.getLast?_cons_of_ne_nil (by simp : y::b::R≠[]),
        List.getLast?_cons_of_ne_nil (by simp : b::R≠[])] at *
      simpa using List.getLast?_eq_some_getLast hp.1
    exact (dcOpen ht.best.1).2 _ _ rfl (List.getLast?_eq_some_getLast hp.1)
  have hb' : longestCycle G S (i::y::b::R) :=
    ⟨hc,fun Q hq => by rw [hL];exact h.best.2 Q hq⟩
  obtain ⟨g,og⟩ := oriented hb'
  refine ⟨_,hb',hL,?_,g,og,?_⟩
  · rw [permSupport he,h₁]
    funext z;apply propext
    simp only [List.nodup_cons,List.mem_cons,verts,plusRoot,without] at hn ⊢
    grind
  have he' : (b::R).map f=(b::R).map g := by
    have hh := ht.next
    have hh' := og.next
    simp only [shift,List.map_cons,List.cons_append,List.cons.injEq] at hh hh'
    simp only [List.map_cons];grind
  intro j hj hji hj'
  apply List.map_inj_left.mp he' j
  rw [h₁] at hj'
  have := he.mem_iff.mp hj
  simpa [hji,hj'] using this

theorem Orbit.displace (h : Orbit G S C f) (hi : i∈C) (hy : S y) (ho : y∉C)
    (ha : adj G y i) (hb : adj G y (f (f i))) :
    ∃ P, longestCycle G S P ∧ P.length=C.length ∧
       verts P=plusRoot (without (verts C) (f i)) y := by
  obtain ⟨P,hP,he,hV,_⟩ := h.displaceSteps hi hy ho ha hb
  exact ⟨P,hP,he,hV⟩

def Peak (G : Graph n) (S : VSet n) (C : WalkList n) (x : Fin n) : Prop :=
  S x ∧ x∉C ∧ ∀ P, longestCycle G S P → ∀ z, S z → z∉P →
    card (into G (verts P) z) ≤ card (into G (verts C) x)

theorem getPeak (hc : longestCycle G S C) (hr : C.length<card S) :
    ∃ P x, longestCycle G S P ∧ Peak G S P x ∧
      ∀ Q y, longestCycle G S Q → Peak G S Q y →
        countIn G (verts P)≤countIn G (verts Q) := by
  have ht := cardSubtract hc.1.2.2.1
  rw [cardList hc.1.2.1] at ht
  obtain ⟨z,hz⟩ := cardPos (S:=diffV S (verts C)) (by omega)
  obtain ⟨m,⟨P,x,hp,hx,ho,rfl⟩,hm⟩ := attain
    (fun t => ∃ P x, longestCycle G S P ∧ S x ∧ x∉P ∧ card (into G (verts P) x)=t) n
    ⟨_,C,z,hc,hz.1,hz.2,rfl⟩
    (by rintro _ ⟨Q,y,_,_,_,rfl⟩;exact cardLe _)
  have hk : Peak G S P x := ⟨hx,ho,fun Q hh y hy he => hm _ ⟨Q,y,hh,hy,he,rfl⟩⟩
  obtain ⟨l,⟨Q,y,hq,hy,rfl⟩,hl⟩ := leastIndex
    (fun t => ∃ Q y, longestCycle G S Q ∧ Peak G S Q y ∧ countIn G (verts Q)=t)
    ⟨_,P,x,hp,hk,rfl⟩
  exact ⟨_,_,hq,hy,fun D w hh hd =>
    Nat.le_of_not_gt (fun h => hl _ h ⟨D,w,hh,hd,rfl⟩)⟩

theorem Orbit.regularPrice (h : Orbit G S C f) (hp : Peak G S C x)
    (hi : into G (verts C) x i) (hj : adj G x (f (f i))) :
    card (into G (verts C) (f i))≤card (into G (verts C) x) := by
  obtain ⟨P,hP,_,hv⟩ := h.displace hi.1 hp.1 hp.2.1 hi.2 hj
  have ho : f i ∉ P := by
    change ¬verts P (f i)
    rw [hv]
    exact fun hh => hh.elim (fun he => hp.2.1 (he ▸ h.step hi.1)) (fun hh => hh.2 rfl)
  have hm := hp.2.2 P hP _ (h.best.1.2.2.1 _ (h.step hi.1)) ho
  have hs : inside (into G (verts C) (f i)) (into G (verts P) (f i)) := by
    intro v hx
    rw [hv]
    exact ⟨Or.inr ⟨hx.1,(adjNe hx.2).symm⟩,hx.2⟩
  exact Nat.le_trans (cardMono hs) hm

end
end MixedForest
