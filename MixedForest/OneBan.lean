import MixedForest.PairArithmetic

/-!
# A one-ban extension of a nearly complete core

A color already represented by the exterior reserve cannot cost a
core edge. This saves a ban even at order four.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {a b i j z : Fin n}

theorem offReserved (hr : rep c R) (hp : adj R u v) (hu : ¬S u)
    {e : Edge n} (he : R e) (hs : endsIn S e) :
    c e ≠ col c u v := by
  intro h
  obtain ⟨f,hf,hR⟩ := hp
  have heq := repInject hr.1 he hR (h.trans (eqCol c hf).symm)
  subst e
  rcases pairVertices hf with h|h <;> unfold endsIn at hs <;> grind

theorem oneBan (hr : rep c R) (hp : adj R u v) (hu : ¬S u)
    (ha : a ≠ b) (hx : x ≠ z)
    (hknown : col c a b = col c u v ∨ col c x z = col c u v)
    (hd : col c a b ≠ col c x z) :
    ∃ G, rep c G ∧ adj G a b ∧ adj G x z ∧ countIn R S ≤ countIn G S + 1 := by
  obtain ⟨G,hG,he,hs⟩ := prescribe hr (L:=[(a,b),(x,z)])
    (by simp [ha,hx]) (by simp [shade,hd])
  refine ⟨G,hG,he (a,b) (by simp),he (x,z) (by simp),?_⟩
  let t := if col c a b = col c u v then col c x z else col c a b
  have hle : countIn (EvenForest.discard c R [t]) S ≤ countIn G S := by
    apply monoSize
    rintro e ⟨⟨he,hh⟩,hi⟩
    refine ⟨hs e ⟨he,?_⟩,hi⟩
    have hne := offReserved hr hp hu he hi
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,shade]
    simp only [t,List.mem_singleton] at hh
    grind
  have hhi := discardLoss hr.1 S [t]
  rw [List.length_singleton] at hhi
  omega

theorem onePrice (hr : rep c R) (hp : adj R u v) (hu : ¬S u)
    (h2 : 2 ∈ F) (hl : 3 ≤ card S) (hs : card S+3=F.sum)
    (hd : chooseTwo (card S)+4 ≤ countIn R S + card S)
    (hn : ¬HasRainbowCopy c F)
    (ha : ¬S a) (hb : ¬S b) (hx : ¬S x) (hz : S z)
    (hne : a ≠ b) (hfree : free a b x)
    (hknown : col c a b = col c u v ∨ col c x z = col c u v) :
    col c a b = col c x z := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,hG,hp',he,hi⟩ := oneBan hr hp hu hne (show x ≠ z by grind) hknown h
  obtain ⟨P,hP,hh,ht⟩ := denseStart (G:=G) hz hl (by omega)
  have hsub : inside S (free a b) := by intro v hv; unfold free; grind
  have hq := pathPrepend (pathWiden hP hsub) hh he hfree (fun h => hx (hP.2.2.1 _ h))
  exact hn (pathAndPair hG hp' h2 ⟨_,hq,rfl⟩ (by rw [List.length_cons]; omega))

theorem secondOff (h : 2 ≤ card S) : ∃ x y, S x ∧ S y ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  have hh := removeOneCard hx
  obtain ⟨y,hy⟩ := cardPos (S:=without S x) (by omega)
  exact ⟨x,y,hx,hy.1,hy.2.symm⟩

theorem oneBanFinish (hr : rep c R) (hp : adj R u v)
    (h2 : 2 ∈ F) (hl : 3 ≤ card S) (hs : card S+3=F.sum)
    (hd : chooseTwo (card S)+4 ≤ countIn R S + card S)
    (hf : inside S (free u v)) (hc : card S+4 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c) : HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro hn
  have hm := free_card (adjNe hp)
  have ht := cardSubtract hf
  obtain ⟨x,y,⟨hx,hx'⟩,⟨hy,hy'⟩,hxy⟩ := secondOff (S:=diffV (free u v) S) (by omega)
  have hu : ¬S u := fun h => (hf _ h).1 rfl
  have hv : ¬S v := fun h => (hf _ h).2 rfl
  have huv := adjNe hp
  have price := fun {a b x z : Fin n} => onePrice (a:=a) (b:=b) (x:=x) (z:=z)
    hr hp hu h2 hl hs hd hn
  have sp (i z : Fin n) (hi : ¬S i) (h : free u v i) (hz : S z) :
      col c i z = col c u v :=
    (price hu hv hi hz huv h (.inl rfl)).symm
  obtain ⟨z,hz⟩ := cardPos (S:=S) (by omega)
  have hux := (price hu hx' hy' hz hx.1.symm ⟨hy.1,hxy.symm⟩
    (.inr (sp _ _ hy' hy hz))).trans (sp _ _ hy' hy hz)
  have hvx := (price hv hx' hy' hz hx.2.symm ⟨hy.2,hxy.symm⟩
    (.inr (sp _ _ hy' hy hz))).trans (sp _ _ hy' hy hz)
  have allSp (i j : Fin n) (hi : ¬S i) (hj : S j) : col c i j = col c u v := by
    by_cases h : i = u
    · subst i
      exact (price hv hx' hu hj hx.2.symm ⟨huv,hx.1.symm⟩ (.inl hvx)).symm.trans hvx
    by_cases h' : i = v
    · subst i
      exact (price hu hx' hv hj hx.1.symm ⟨huv.symm,hx.2.symm⟩ (.inl hux)).symm.trans hux
    exact sp i j hi ⟨h,h'⟩ hj
  have off (a b : Fin n) (ha : ¬S a) (hab : a ≠ b) : col c a b = col c u v := by
    by_cases hb : S b
    · exact allSp a b ha hb
    have hh : ∃ i, ¬S i ∧ free a b i := by
      have hsub : inside S (free a b) := by intro i hi; unfold free; grind
      have hw := free_card hab
      have hh := cardSubtract hsub
      obtain ⟨i,hi⟩ := cardPos (S:=diffV (free a b) S) (by omega)
      exact ⟨i,hi.2,hi.1⟩
    obtain ⟨i,hi,hif⟩ := hh
    exact (price ha hb hi hz hab hif (.inr (allSp i z hi hz))).trans (allSp i z hi hz)
  have hc' := offCore (S:=S) hr [col c u v] (by
    intro e he
    have hne : e.val.1 ≠ e.val.2 := by have := e.property; omega
    rw [edgeCol c e,List.mem_singleton]
    by_cases h : S e.val.1
    · rw [colSym]
      exact off _ _ (fun ht => he ⟨h,ht⟩) hne.symm
    exact off _ _ h hne)
  rw [List.length_singleton] at hc'
  have := countCap (EvenForest.discard c R [col c u v]) S
  omega

end
end MixedForest
