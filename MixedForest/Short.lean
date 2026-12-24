import MixedForest.AddOdd

/-!
# Two short terminal implications on at least five vertices
The three-color assertions are elementary proofs of the relevant
P₃ ⊔ P₂ and P₄ results. A rainbow matching with two edges uses the
checked matching theorem of EvenForest.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {a b d z w : Fin n}

theorem pairList (c : Coloring n) (h : x ≠ y) :
    (edgeBetween x y).map c = [col c x y] := by
  obtain ⟨e,he⟩ := pairExists h
  have := eqCol c (show e ∈ edgeBetween x y by simp [he])
  simp [he,this]

theorem freshVertex {P : WalkList n} (hd : P.Nodup) (hl : P.length < n) :
    ∃ x, x ∉ P := by
  have h := cardOutside (verts P)
  rw [cardList hd] at h
  exact cardPos (S:=outside (verts P)) (by omega)

theorem twoHostPairs (hn : 5 ≤ n) (hk : 2 ≤ UsesColors c) :
    ∃ x y u v, [x,y,u,v].Nodup ∧ col c x y ≠ col c u v := by
  have hp : HasRainbowCopy c (matching 2) := by
    apply Classical.byContradiction
    intro h
    have ht := arWitness h
    rw [twoEdgesLarger hn] at ht
    omega
  obtain ⟨ps,⟨hl,hd⟩,hc⟩ := hp
  change ps.map List.length = [2,2] at hl
  obtain ⟨P,ps,rfl,hp,hps⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨Q,ps',rfl,hq,hps'⟩ := List.map_eq_cons_iff.mp hps
  have hz := List.map_eq_nil_iff.mp hps'
  subst ps'
  have aux (P : WalkList n) (h : P.length = 2) : ∃ a b, P = [a,b] := by
    cases P with
    | nil => simp at h
    | cons a P =>
      cases P with
      | nil => simp at h
      | cons b P => simp at h; simp [h]
  obtain ⟨x,y,rfl⟩ := aux P hp
  obtain ⟨u,v,rfl⟩ := aux Q hq
  simp at hd
  simp [pathEdges,pairList c hd.1.1,pairList c hd.2.2] at hc
  exact ⟨x,y,u,v,by simpa using hd,hc⟩

def TwoColors (i j l : Nat) := l = i ∨ l = j

theorem smallPalette {i j : Nat}
    (h : ∀ x y, x ≠ y → TwoColors i j (col c x y)) :
    UsesColors c ≤ 2 := by
  rw [← paletteSize]
  apply lenSubset (distinctErase _) (r:=[i,j])
  intro z hz
  obtain ⟨e,_,rfl⟩ := (memColors _).mp hz
  have he : c e = col c e.val.1 e.val.2 := by simp [col,edgeBetween,e.property]
  simpa [he,TwoColors] using h e.val.1 e.val.2 (by have := e.property;omega)

def Fork (c : Coloring n) :=
  ∃ a b d u v, [a,b,d,u,v].Nodup ∧ col c a b ≠ col c b d ∧
    col c a b ≠ col c u v ∧ col c b d ≠ col c u v

theorem forkRule (h : ¬Fork c) (hd : [x,y,z,u,v].Nodup)
    (hh : col c x y ≠ col c u v) : TwoColors (col c x y) (col c u v) (col c y z) := by
  apply Classical.byContradiction
  intro he
  exact h ⟨x,y,z,u,v,hd,fun h => he (.inl h.symm),hh,fun h => he (.inr h)⟩

theorem forkCross (h : ¬Fork c) (hd : [x,y,u,v,w].Nodup)
    (hh : col c x y ≠ col c u v) : TwoColors (col c x y) (col c u v) (col c x u) := by
  apply Classical.byContradiction
  intro hno
  simp at hd
  have hx := forkRule (x:=x) (y:=y) (z:=w) (u:=u) (v:=v) h (by simp;grind) hh
  have hu := forkRule (x:=u) (y:=v) (z:=w) (u:=x) (v:=y) h (by simp;grind) hh.symm
  have hs := colSym c w v
  have hs' := colSym c u x
  have hs'' := colSym c x y
  unfold TwoColors at *
  have hw : col c y w = col c u v := by
    apply Classical.byContradiction
    intro hw
    exact h ⟨x,u,v,y,w,by simp;grind,by grind,by grind,by grind⟩
  have hw' : col c v w = col c x y := by
    apply Classical.byContradiction
    intro hw'
    exact h ⟨u,x,y,v,w,by simp;grind,by grind,by grind,by grind⟩
  exact h ⟨y,w,v,x,u,by simp;grind,by grind,by grind,by grind⟩

theorem forkAtFirst (h : ¬Fork c) (hn : 5 ≤ n)
    (hd : [x,y,u,v].Nodup) (hh : col c x y ≠ col c u v)
    (hz : x ≠ z) : TwoColors (col c x y) (col c u v) (col c x z) := by
  obtain ⟨w,hw⟩ := freshVertex hd (by simp;omega)
  simp at hd hw
  by_cases hz' : z = y
  · exact .inl (by rw [hz'])
  by_cases hu : z = u
  · subst z
    exact forkCross (w:=w) h (by simp;grind) hh
  by_cases hv : z = v
  · subst z
    rw [colSym c u v] at hh ⊢
    exact forkCross (w:=w) h (by simp;grind) hh
  rw [colSym c x y] at hh ⊢
  exact forkRule h (by simp;grind) hh

theorem forkExists (hn : 5 ≤ n) (hk : 3 ≤ UsesColors c) : Fork c := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,y,u,v,hd,hh⟩ := twoHostPairs (c:=c) hn (by omega)
  have hfirst (a b : Fin n) (ha : a ∈ [x,y,u,v]) (hne : a ≠ b) :
      TwoColors (col c x y) (col c u v) (col c a b) := by
    simp at hd ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact forkAtFirst h hn (by simp;grind) hh hne
    · rw [colSym c x a] at hh ⊢
      exact forkAtFirst h hn (by simp;grind) hh hne
    · exact Or.symm (forkAtFirst h hn (by simp;grind) hh.symm hne)
    · rw [colSym c u a] at hh ⊢
      exact Or.symm (forkAtFirst h hn (by simp;grind) hh.symm hne)
  have hb : UsesColors c ≤ 2 := by
    apply smallPalette (i:=col c x y) (j:=col c u v)
    intro a b hab
    by_cases ha : a ∈ [x,y,u,v]
    · exact hfirst _ _ ha hab
    by_cases hb : b ∈ [x,y,u,v]
    · rw [colSym c a b];exact hfirst _ _ hb hab.symm
    have hc := hfirst x u (by simp) (by simp at hd;grind)
    simp at hd ha hb
    have h1 := colSym c y x
    have h2 := colSym c v u
    have h3 := colSym c u x
    apply Classical.byContradiction
    intro hno
    unfold TwoColors at *
    rcases hc with he|he
    · exact h ⟨v,u,x,a,b,by simp;grind,by grind,by grind,by grind⟩
    exact h ⟨y,x,u,a,b,by simp;grind,by grind,by grind,by grind⟩
  omega

theorem shortPair (hn : 5 ≤ n) : antiRamsey n [3,2] ≤ 2 := by
  apply arBound.mpr
  intro d hd
  apply Nat.le_of_not_gt
  intro hk
  obtain ⟨x,y,z,u,v,hq,h1,h2,h3⟩ := forkExists hn hk
  apply hd
  refine ⟨[[x,y,z],[u,v]],⟨rfl,by simpa using hq⟩,?_⟩
  simp at hq
  simp [pathEdges,pairList d hq.1.1,pairList d hq.2.1.1,pairList d hq.2.2.2,h1,h2,h3]

theorem noFourRule (h : ¬ HasRainbowCopy c [4]) (hd : [x,y,z,w].Nodup)
    (hh : col c x y ≠ col c y z) : TwoColors (col c x y) (col c y z) (col c z w) := by
  apply Classical.byContradiction
  intro he
  apply h
  refine ⟨[[x,y,z,w]],⟨rfl,by simpa using hd⟩,?_⟩
  unfold TwoColors at he
  simp at hd
  simp [pathEdges,pairList c hd.1.1,pairList c hd.2.1.1,pairList c hd.2.2]
  grind

theorem forkAttachment (hn : ¬HasRainbowCopy c [4]) (hd : [a,b,d,u,v].Nodup)
    (h1 : col c a b ≠ col c b d) (h2 : col c a b ≠ col c u v)
    (h3 : col c b d ≠ col c u v) :
    col c a u = col c b d := by
  simp at hd
  have h1' := colSym c d b
  have h2' := colSym c b a
  have h3' := colSym c v u
  have h4' := colSym c b u
  have h5' := colSym c u a
  have hp : col c u b = col c u v := by
    apply Classical.byContradiction
    intro h
    have ha := noFourRule (x:=v) (y:=u) (z:=b) (w:=a) hn (by simp;grind) (by grind)
    have hb := noFourRule (x:=v) (y:=u) (z:=b) (w:=d) hn (by simp;grind) (by grind)
    unfold TwoColors at *
    grind
  have ha := noFourRule (x:=d) (y:=b) (z:=a) (w:=u) hn (by simp;grind) (by grind)
  have hb := noFourRule (x:=d) (y:=b) (z:=u) (w:=a) hn (by simp;grind) (by grind)
  unfold TwoColors at *
  grind

theorem shortFour (hn : 5 ≤ n) : antiRamsey n [4] ≤ 2 := by
  apply arBound.mpr
  intro c h
  apply Nat.le_of_not_gt
  intro hk
  obtain ⟨a,b,d,u,v,hd,h1,h2,h3⟩ := forkExists hn hk
  have ha := forkAttachment h hd h1 h2 h3
  simp at hd
  have hx := colSym c b a
  have hy := colSym c d b
  have hz := colSym c v u
  have hw := colSym c v d
  have hb := forkAttachment (a:=d) (b:=b) (d:=a) (u:=v) (v:=u)
    h (by simp;grind) (by grind) (by grind) (by grind)
  have ht := noFourRule (x:=a) (y:=u) (z:=v) (w:=d) h (by simp;grind) (by grind)
  unfold TwoColors at ht
  grind


theorem twoBudgetOrder (h : IsMixed F) (hm : matchingBudget F = 2) :
    F.Perm [3,2] := by
  have hs := h.sizes
  have hl := budget_length h.1
  obtain ⟨k,hk,ho⟩ := h.2.1
  have hp := List.perm_cons_erase hk
  have he := hp.length_eq
  have hkv := h.1 k hk
  have ht := (perm_parameters hp).1
  generalize hj : F.erase k = J at hp he ht
  rw [List.length_cons] at he
  cases J with
  | nil => simp at he;omega
  | cons j J =>
    have hj' := h.1 j (hp.mem_iff.mpr (by simp))
    have hnil : J = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at he;omega)
    subst J
    obtain ⟨v,hv,hv'⟩ := h.2.2
    rw [hp.mem_iff] at hv
    simp at hv
    simp only [matchingBudget] at ht
    rwa [show k = 3 by omega,show j = 2 by omega] at hp

theorem twoBudget (h : IsMixed F) (hm : matchingBudget F = 2) (hn : F.sum ≤ n) :
    antiRamsey n F = mixedValue n F := by
  refine Nat.le_antisymm ?_ (classification_lower _ _ h hn)
  have hp := twoBudgetOrder h hm
  rw [perm_ar hp hn,perm_value hp]
  have hs := h.sizes
  have hval : mixedValue n [3,2] = 2 := by
    by_cases he : n = 5
    · subst n;decide
    simp [mixedValue,evenCount,matchingBudget,he,splitValue,chooseTwo]
  rw [hval]
  exact shortPair (by omega)

end
end MixedForest
