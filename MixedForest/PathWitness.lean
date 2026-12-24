import MixedForest.Initial

/-! # Representative extensions for a prescribed realization -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {P : WalkList n} {ps : List (WalkList n)} {e : Edge n}

/-- Preserve every edge of the specified rainbow copy in a full representative. -/
theorem representativeOfLists (hr : ((ps.flatMap pathEdges).map c).Nodup) :
    ∃ G, rep c G ∧ ∀ Q ∈ ps, linked G Q := by
  let H := onEdges (ps.flatMap pathEdges)
  have hi : rainbow c H := by
    apply mappedDistinct (edgeListNodup H)
    exact fun e he f hf => injectList hr ((memEdges e).mp he) ((memEdges f).mp hf)
  obtain ⟨G,hg,he⟩ := extendRainbow hi
  exact ⟨G,hg,fun Q hQ e h => he e (List.mem_flatMap.mpr ⟨Q,hQ,h⟩)⟩

theorem pathRepresentative (hk : 0 < k) (hc : HasRainbowCopy c [k]) :
    ∃ G, rep c G ∧ hasPath G (allV n) k := by
  obtain ⟨ps,⟨hl,hn⟩,hr⟩ := hc
  obtain ⟨G,hg,he⟩ := representativeOfLists hr
  rcases ps with _|⟨P,_|⟨Q,qs⟩⟩
  · simp at hl
  · simp at hl hn
    exact ⟨G,hg,P,⟨List.ne_nil_of_length_pos (by omega),hn,fun _ _ => trivial,
      he P (by simp)⟩,hl⟩
  simp at hl

theorem freshOff (hr : rep c G) (he : e ∈ edgeBetween x y) (_hx : ¬S x)
    (hc : ∀ f, G f → endsIn S f → c f ≠ c e) :
    ∃ R, rep c R ∧ adj R x y ∧ subgraph (induced G S) R := by
  refine ⟨_,exchange hr e,⟨e,he,.inl rfl⟩,?_⟩
  exact fun f hf => Or.inr ⟨hf.1,hc _ hf.1 hf.2⟩

theorem pathRestrict (hp : pathOn G S P) :
    pathOn (induced G (verts P)) (verts P) P :=
  ⟨hp.1,hp.2.1,fun _ h => h,fun _ hf => ⟨hp.2.2.2 _ hf,
    pathEnds hf _ (.inl rfl),pathEnds hf _ (.inr rfl)⟩⟩

theorem sixTuple (h : P.length=6) :
    ∃ a b c d e f, P = [a,b,c,d,e,f] := by
  rcases P with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,Q⟩⟩⟩⟩⟩⟩ <;> simp at h
  subst Q
  exact ⟨_,_,_,_,_,_,rfl⟩

theorem sixSpoke (hr : rep c R) (hp : pathOn R S P) (hl : P.length=6)
    (hx : x ∉ P) (hy : y ∈ P) (he : adj R x y) : HasRainbowCopy c [3,4] := by
  obtain ⟨u,v,w,d,e,f,rfl⟩ := sixTuple hl
  have h1 : adj R u v := indexAdj hp.2.2.2 hp.2.1 (i:=0) rfl rfl
  have h2 : adj R v w := indexAdj hp.2.2.2 hp.2.1 (i:=1) rfl rfl
  have h3 : adj R w d := indexAdj hp.2.2.2 hp.2.1 (i:=2) rfl rfl
  have h4 : adj R d e := indexAdj hp.2.2.2 hp.2.1 (i:=3) rfl rfl
  have h5 : adj R e f := indexAdj hp.2.2.2 hp.2.1 (i:=4) rfl rfl
  have hd := hp.2.1
  simp at hd hx hy
  have htr (x : Fin n) : allV n x := trivial
  have hdef := path3 (htr d) (htr e) (htr f) h4 h5 (by grind)
  have huvw := path3 (htr u) (htr v) (htr w) h1 h2 (by grind)
  have hwdef := path4 (htr w) (htr d) (htr e) (htr f) h3 h4 h5 (by grind) (by grind) (by grind)
  have huvwd := path4 (htr u) (htr v) (htr w) (htr d) h1 h2 h3 (by grind) (by grind) (by grind)
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact splitPack hr (path3 (htr x) (htr _) (htr _) he h1 (by grind)) hwdef
      (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl
  · exact splitPack hr (path3 (htr x) (htr _) (htr _) he (adjSym h1) (by grind)) hwdef
      (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl
  · exact splitPack hr hdef (path4 (htr u) (htr _) (htr _) (htr _) h1 h2 (adjSym he) (by grind) (by grind) (by grind))
      (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl
  · exact splitPack hr huvw (path4 (htr x) (htr _) (htr _) (htr _) he h4 h5 (by grind) (by grind) (by grind))
      (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl
  · exact splitPack hr (path3 (htr x) (htr _) (htr _) he h5 (by grind)) huvwd
      (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl
  exact splitPack hr (path3 (htr x) (htr _) (htr _) he (adjSym h5) (by grind)) huvwd
    (by simp;grind) (by simp : 3 ∈ [3,4]) rfl rfl


theorem egAvoid (hk : 1 ≤ k) (he : ¬hasPath G S k) :
    2*countIn G S + card S ≤ (k-1)*card S :=
  egPathBound fun _ hp => Nat.le_of_not_gt fun h =>
    he (pathLengthDown hp hk (by omega))

theorem outsideDecompose (h : ∀ x y, ¬S x → S y → ¬adj G x y) :
    size G = countIn G S + countIn G (outside S) := by
  apply splitSize
  · intro e
    constructor
    · intro he
      have h1 := h e.val.1 e.val.2
      have ha := edgeAdj he
      have hb := adjSym ha
      have h2 := h e.val.2 e.val.1
      unfold induced endsIn outside
      grind
    exact fun t => Or.elim t (fun h => h.1) (fun h => h.1)
  exact fun _ ha hb => hb.2.1 ha.2.1

theorem sixPart (hr : rep c R) (hp : pathOn R S P) (hl : P.length=6)
    (hn : ¬HasRainbowCopy c [3,4]) :
    UsesColors c = countIn R (verts P) + countIn R (outside (verts P)) ∧
    2*countIn R (outside (verts P)) ≤ n-6 ∧
    ∀ x y, x ∉ P → y ∈ P → ∀ e ∈ edgeBetween x y,
      ∃ f, R f ∧ endsIn (verts P) f ∧ c f = c e := by
  have hd := cardOutside (verts P)
  rw [cardList hp.2.1,hl] at hd
  refine ⟨(repSize hr).symm.trans (outsideDecompose (fun _ _ hx hy he =>
      hn (sixSpoke hr hp hl hx hy he))),?_,?_⟩
  · have hf : ¬hasPath R (outside (verts P)) 3 := by
      rintro ⟨Q,hq,hQ⟩
      obtain ⟨B,hb,hB⟩ := pathLengthDown (pathRestrict hp) (k:=4) (by decide) (by omega)
      exact hn (splitPack hr hq (pathLift hb (fun _ h => h.1))
        (fun _ h h' => hq.2.2.1 _ h (hb.2.2.1 _ h')) (m:=3) (by simp) hQ (by simp [hB]))
    have := egAvoid (by decide) hf
    omega
  intro x y hx hy e he
  apply Classical.byContradiction
  intro h
  obtain ⟨G,hG,ha,hsub⟩ := freshOff (S:=verts P) hr he hx
    (fun f hf ht hc => h ⟨f,hf,ht,hc⟩)
  exact hn (sixSpoke hG (pathLift (pathRestrict hp) hsub) hl hx hy ha)

end
end MixedForest
