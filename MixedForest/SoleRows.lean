import MixedForest.SpareRows

/-! # Exclusive representatives and one genuine even entrance -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d : Nat}

def soleNeighbors (c : Coloring n) (G : Graph n) (x : Fin n) : VSet n := fun y =>
  adj G x y ∧ col c x y ∉ survivors c x

theorem solePrice (hr : rep c G) (ha : ¬HasRainbowCopy c F) (x : Fin n) :
    UsesColors c ≤ antiRamsey (n-1) F + card (soleNeighbors c G x) := by
  have h : UsesColors c ≤ ((survivors c x) ++ ((vertices (soleNeighbors c G x)).map (col c x))).length := by
    apply lenSubset (distinctErase _)
    intro i hi
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    obtain ⟨f,hf,hc⟩ := hr.2 e
    apply List.mem_append.mpr
    by_cases he : c e ∈ survivors c x
    · exact .inl he
    have hfx : incident f x := Classical.byContradiction fun h => he (memSurvivors.mpr ⟨f,h,hc⟩)
    have hxy : f ∈ edgeBetween x (other x f) := by simp [recover hfx]
    have heq := (eqCol c hxy).symm.trans hc
    exact .inr (List.mem_map.mpr ⟨other x f,vertexMem.mpr ⟨⟨f,hxy,hf⟩,by rwa [heq]⟩,heq⟩)
  have hb : (survivors c x).length≤antiRamsey (n-1) F := by
    apply Nat.le_of_not_gt;intro he
    apply ha;apply InCopy.forget (S:=without (allV n) x);apply paletteCopy
    have h1 := removeOneCard (X:=allV n) (x:=x) trivial
    rw [cardAll] at h1
    rw [show card (without (allV n) x)=n-1 by omega]
    have hh : induced (complete n) (without (allV n) x) = endsIn (without (allV n) x) := by
      funext e;apply propext;simp [induced,complete]
    unfold survivors at he
    rw [hh] at he
    exact he
  rw [List.length_append,List.length_map] at h
  exact Nat.le_trans h (Nat.add_le_add_right hb _)

theorem soleKeep (hs : subgraph (EvenForest.discard c G [shade c (x,y)]) R)
    (hne : x≠y) (ha : a≠x) (hb : a≠y) : inside (soleNeighbors c G a) (neighbors R a) := by
  intro v hv
  apply adjAfterOne hs hv.1
  intro he
  obtain ⟨e,he'⟩ := getEdge hne
  apply hv.2
  apply memSurvivors.mpr
  refine ⟨e,?_,(eqCol c he').trans he.symm⟩
  intro hi
  exact ((pairEnds he').2.2 a hi).elim ha hb

theorem soleFirst (hr : rep c G) (x : Fin n)
    (hs : subgraph (EvenForest.discard c G [i]) R)
    (hv : inside (soleNeighbors c G x) V) :
    card (soleNeighbors c G x) ≤ card (into R V x) + 1 := by
  let W := fun v => soleNeighbors c G x v ∧ col c x v=i
  have hw : card W≤1 := by
    apply Nat.le_of_not_gt;intro hh
    obtain ⟨u,v,⟨hu,h₁⟩,⟨hv,h₂⟩,hne⟩ := twoVerts (A:=W) hh
    exact hne (spokeUnique hr.1 hu.1 hv.1 (h₁.trans h₂.symm))
  have hm := cardMono (show inside (diffV (soleNeighbors c G x) W) (into R V x) from
    fun _ h => ⟨hv _ h.1,adjAfterOne hs h.1.1 (fun he => h.2 ⟨h.1,he⟩)⟩)
  have := cardAfter (soleNeighbors c G x) W;omega

theorem soleEntrance (hr : rep c G) (hs : apart A B)
    (hV : ∀ v, A v → inside (soleNeighbors c G v) B)
    (hsu : card B+2≤card A) (hd : ∀ x, A x → k+1≤card (soleNeighbors c G x)) :
    ∃ R P U V, rep c R ∧ pathOn R (unionV A B) P ∧ P.length=2*k+2 ∧
      inside U A ∧ inside V B ∧ card U+k+2=card A ∧ card V+k=card B ∧
      apart (verts P) (unionV U V) ∧
      ∀ x, U x → card (soleNeighbors c G x) ≤ card (into R V x)+k := by
  obtain ⟨Y,Z,X,f,hY,hZ,hX,hm⟩ := saturateRows (soleNeighbors c G) hV (by omega)
  obtain ⟨x,y,hx,hy,hne⟩ := twoVerts (A:=X) (by omega)
  obtain ⟨R,hR,ha,hb⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  have hr' : subgraph (EvenForest.discard c G [shade c (x,y)]) R := hb
  have hx' := hY _ (hm.rows _ hx)
  have hy' := hY _ (hm.rows _ hy)
  have hh (v) (hv : Z v) : inside (soleNeighbors c G (f v)) (neighbors R (f v)) :=
    soleKeep hr' hne (hm.spare _ _ hx hv).symm (hm.spare _ _ hy hv).symm
  have hc : CanStart R (without A x) Z f y := by
    refine ⟨⟨hy',hne.symm⟩,fun v => hm.spare y v hy,?_,hm.inj⟩
    intro v hv
    exact ⟨⟨hY _ (hm.mate _ hv).1,(hm.spare _ _ hx hv).symm⟩,adjSym (hh v hv v (hm.mate _ hv).2)⟩
  have h0 := soleFirst hr y hr' (hm.closed _ (hm.rows _ hy))
  have h1 (v) (hv : Z v) : k≤card (into R Z (f v)) := by
    have hi := hm.closed _ (hm.mate _ hv).1
    have hu := cardMono (show inside (soleNeighbors c G (f v)) (into R Z (f v)) from
      fun w hw => ⟨hi w hw,hh v hv w hw⟩)
    have := hd _ (hY _ (hm.mate _ hv).1);omega
  obtain ⟨P,U,V,hP,hhead,hl,hU,hW,hu,hv,he⟩ := alternatingPath (A:=without A x) (B:=B)
    (fun _ h => hs _ h.1) hZ hc (by have := hd _ hy';omega) h1
  have hxP : x ∉ P := fun h => (hP.2.2.1 _ h).elim (fun h => h.2 rfl) (hs _ hx')
  have hi : inside (unionV (without A x) B) (unionV A B) :=
    fun _ h => h.elim (fun h => .inl h.1) Or.inr
  have hp := pathPrepend (pathWiden hP hi) hhead (ha (x,y) (by simp)) (.inl hx') hxP
  refine ⟨R,x::P,U,V,hR,hp,by simp;omega,fun _ h => (hU _ h).1,hW,
    by have := removeOneCard hx';omega,hv,?_,?_⟩
  · intro v h h'
    rcases List.mem_cons.mp h with rfl|h
    · exact h'.elim (fun h => (hU _ h).2 rfl) (fun h => hs _ hx' (hW _ h))
    exact he v h h'
  intro v hv'
  have hne' : v≠y := fun h => he v (h ▸ List.mem_of_head? hhead) (.inl hv')
  have hs' := soleKeep hr' hne (hU _ hv').2 hne'
  have ht := cardMono (show inside (soleNeighbors c G v) (into R B v) from
    fun w hw => ⟨hV v (hU _ hv').1 _ hw,hs' w hw⟩)
  have := rowRemaining (x:=v) (G:=R) hW
    (show k+(card (into R B v)-k) ≤ card (into R B v) by
      have := hd v (hU _ hv').1;omega) hv
  omega


/-- Split the even and odd lists without changing their total matching budget. -/
theorem splitParity (F : List Nat) :
    ∃ E O, F.Perm (E++O) ∧ (∀ i∈E, i%2=0) ∧ (∀ i∈O, i%2=1) ∧
      E.sum=2*matchingBudget E ∧ O.length=oddCount F ∧
      matchingBudget F=matchingBudget E+matchingBudget O := by
  induction F with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp,by simp,rfl,rfl,rfl⟩
  | cons i F ih =>
    obtain ⟨E,O,h,hE,hO,hs,hl,hb⟩ := ih
    rw [oddCount,matchingBudget]
    by_cases he : i%2=0
    · refine ⟨i::E,O,h.cons i,?_,hO,?_,by omega,?_⟩
      · intro j hj;rcases List.mem_cons.mp hj with rfl|hj
        · exact he
        exact hE j hj
      · rw [List.sum_cons,matchingBudget];omega
      rw [matchingBudget];omega
    refine ⟨E,i::O,(h.cons i).trans List.perm_middle.symm,hE,?_,hs,?_,?_⟩
    · intro j hj;rcases List.mem_cons.mp hj with rfl|hj
      · omega
      exact hO j hj
    · rw [List.length_cons];omega
    rw [matchingBudget];omega

/-- One genuine host edge begins the concatenation of all even components.
Only its two ends can lose a representative of an exclusive color. -/
theorem independentRows (hr : rep c G) (hf : IsMixed F)
    (hi : noCross G A A)
    (hs : card (outside A) + oddCount F + 2 ≤ card A)
    (hd : ∀ v, A v → matchingBudget F ≤ card (soleNeighbors c G v) + 1) :
    HasRainbowCopy c F := by
  obtain ⟨E,O,h,hE,hO,hsum,hl,hb⟩ := splitParity F
  have he : 1≤matchingBudget E := by
    obtain ⟨i,hh,he⟩ := hf.2.2
    have := hf.1 i hh
    have hmem := (List.mem_append.mp (h.mem_iff.mp hh)).resolve_right
      (fun hi => by have := hO i hi;omega)
    have : i≤E.sum := by
      have hp := perm_total (List.perm_cons_erase hmem)
      rw [List.sum_cons] at hp;omega
    omega
  have ho : 1≤matchingBudget O := by
    obtain ⟨i,hh,he⟩ := hf.2.1
    have := hf.1 i hh
    have hmem := (List.mem_append.mp (h.mem_iff.mp hh)).resolve_left
      (fun hi => by have := hE i hi;omega)
    have hp := (perm_parameters (List.perm_cons_erase hmem)).1
    rw [matchingBudget] at hp;omega
  let k := matchingBudget E-1
  have hk : k+1=matchingBudget E := by unfold k;omega
  have ha : apart A (outside A) := fun _ hx hy => hy hx
  have hv (v) (hv : A v) : inside (soleNeighbors c G v) (outside A) :=
    fun u hu ha => hi _ _ hv ha hu.1
  obtain ⟨R,P,U,V,hR,hP,hℓ,hU,hV,hu,hv',he,hgood⟩ :=
    soleEntrance (k:=k) hr ha hv (by omega) (by intro v hv;have := hd v hv;omega)
  have h₁ : Packs R (verts P) E :=
    Packs.cut ⟨hP.1,hP.2.1,fun _ h => h,hP.2.2.2⟩ (by omega : P.length=E.sum)
  have h₂ : Packs R (unionV U V) O := by
    apply alternateOdds (fun v hu hv => ha v (hU _ hu) (hV _ hv)) (by omega) hO
    intro v hw
    have := hgood v hw
    have := hd _ (hU _ hw);omega
  exact ((h₁.append h₂ he).perm h.symm).rainbowCopy hR

theorem exclusiveRows (hr : rep c G) (hf : IsMixed F)
    (hk : antiRamsey (n-1) F + (matchingBudget F-1)≤UsesColors c)
    (hi : noCross G A A)
    (hs : n + oddCount F + 2 ≤ 2*card A) : HasRainbowCopy c F := by
  apply Classical.byContradiction;intro hn
  apply hn
  apply independentRows hr hf hi (by have := cardOutside A;omega)
  intro v _
  have := solePrice hr hn v;omega

end
end MixedForest
