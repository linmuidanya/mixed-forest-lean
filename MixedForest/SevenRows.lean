import MixedForest.TightReserve

/-! # The two seven-vertex residual configurations -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem path2 (hx : S x) (hy : S y) (he : adj G x y) : pathOn G S [x,y] :=
  pathPrepend (pathSingleton _ hy) rfl he hx (by simpa using adjNe he)

theorem path3 (hx : S x) (hy : S y) (hz : S z)
    (he : adj G x y) (hf : adj G y z) (hn : x ≠ z) : pathOn G S [x,y,z] :=
  pathPrepend (path2 hy hz hf) rfl he hx (by simp [adjNe he,hn])

theorem path4 (hx : S x) (hy : S y) (hz : S z) (ha : S a)
    (he : adj G x y) (hf : adj G y z) (hg : adj G z a)
    (hn : x ≠ z) (hn' : x ≠ a) (hn'' : y ≠ a) : pathOn G S [x,y,z,a] :=
  pathPrepend (path3 hy hz ha hf hg hn'') rfl he hx (by simp [adjNe he,hn,hn'])

theorem packsSeven (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum = 9)
    {P : WalkList n} (hp : pathOn R (free u v) P) (hl : P.length=4)
    (hz : free u v z) (hne : z ∉ P)
    (ha : inside A (free u v)) (hc : 2 ≤ card (diffV A (verts P)))
    (hadj : ∀ x, A x → adj R z x) : HasRainbowCopy c F := by
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts hc
  have hq := path3 (ha _ hx.1) hz (ha _ hy.1) (adjSym (hadj _ hx.1)) (hadj _ hy.1) hxy
  apply threePack hr.full hr.pair hq hp _ h2 h3 (by decide) rfl (by omega)
  intro a ht
  change a ∈ [x,z,y] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact hx.2
  · exact hne
  exact hy.2

theorem sevenJoined (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum = 9)
    (hl : inside L (free u v)) (hu : inside U (free u v))
    (hc : card L = 5) (hc' : card U = 2) (hf : fullCut R L U)
    (he : countIn R L = 1) : HasRainbowCopy c F := by
  obtain ⟨p,q,hp,hq,hpq⟩ := someEdge (G:=R) (S:=L) (by omega)
  obtain ⟨a,b,ha,hb,hab⟩ := twoVerts (A:=U) (by omega)
  have h1 := removeOneCard hp
  have h2' := removeOneCard (x:=q) (X:=without L p) ⟨hq,(adjNe hpq).symm⟩
  obtain ⟨x,hx⟩ := cardPos (S:=without (without L p) q) (by omega)
  have hx' := hx.1.1
  have ht := path4 (hl _ hp) (hl _ hq) (hu _ ha) (hl _ hx')
    hpq (hf _ _ hq ha) (hf.symm _ _ ha hx') (adjNe (hf _ _ hp ha)) hx.1.2.symm hx.2.symm
  apply packsSeven hr h2 h3 hs ht rfl (hu _ hb)
    (by simp [(adjNe (hf _ _ hp hb)).symm,(adjNe (hf _ _ hq hb)).symm,hab.symm,
      (adjNe (hf _ _ hx' hb)).symm]) hl _ (fun _ h => hf.symm _ _ hb h)
  have h3' := removeOneCard hx
  apply Nat.le_trans (m:=card (without (without (without L p) q) x)) (by omega)
  apply cardMono
  intro z hz
  exact ⟨hz.1.1.1,by
    change z ∉ [p,q,a,x]
    simp [hz.1.1.2,hz.1.2,hz.2,adjNe (hf _ _ hz.1.1.1 ha)]⟩

theorem hasOther (hd : 2 ≤ degreeIn G S x) (y : Fin n) :
    ∃ z, S z ∧ adj G x z ∧ z ≠ y := by
  obtain ⟨a,b,ha,hb,hab⟩ := twoVerts hd
  have h1 := indAdj.mp ha
  have h2 := indAdj.mp hb
  by_cases h : a=y
  · subst a; exact ⟨b,h2.2.2,h2.1,hab.symm⟩
  exact ⟨a,h1.2.2,h1.1,h⟩

theorem sevenThinPath
    (hh : card (fun x => L x ∧ 2 ≤ degreeIn R L x) = 2)
    (hc : ∀ x y, L x → L y → 2 ≤ degreeIn R L x → 2 ≤ degreeIn R L y → x ≠ y → adj R x y) :
    hasPath R L 4 := by
  let X : VSet n := fun x => L x ∧ 2 ≤ degreeIn R L x
  change card X = 2 at hh
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts (A:=X) (by omega)
  have he := hc x y hx.1 hy.1 hx.2 hy.2 hxy
  obtain ⟨a,ha,ha',ha''⟩ := hasOther hx.2 y
  obtain ⟨b,hb,hb',hb''⟩ := hasOther hy.2 x
  have hab : a ≠ b := by
    intro h; subst b
    have h2 : 2 ≤ degreeIn R L a := by
      have h1 := removeOneCard (x:=x) (X:=neighbors (induced R L) a)
        (indAdj.mpr ⟨adjSym ha',ha,hx.1⟩)
      have h' : 0 < card (without (neighbors (induced R L) a) x) :=
        List.length_pos_of_mem ((vertexMem (v:=y)).mpr ⟨indAdj.mpr ⟨adjSym hb',ha,hy.1⟩,hxy.symm⟩)
      unfold degreeIn deg
      omega
    have hh' := removeOneCard hx
    have ht := removeOneCard (x:=y) (X:=without X x) ⟨hy,hxy.symm⟩
    have ha3 := removeOneCard (x:=a) (X:=without (without X x) y)
      ⟨⟨⟨ha,h2⟩,(adjNe ha').symm⟩,ha''⟩
    omega
  exact ⟨_,path4 ha hx.1 hy.1 hb (adjSym ha') he hb' ha'' hab hb''.symm,rfl⟩


theorem unchangedEdges (h : subgraph G H) (he : countIn H S ≤ countIn G S) :
    induced G S = induced H S := by
  funext e
  refine propext ⟨fun hg => ⟨h _ hg.1,hg.2⟩,?_⟩
  intro ht
  exact ⟨edgeOfAdj (equalityCount h he ht.2.1 ht.2.2 (edgeAdj ht.1)) e
    (by simp [onEdges,edgeBetween,e.property]),ht.2⟩

theorem sevenThin (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum = 9)
    (hc : ClosedPath H (free u v)) (hg : subgraph R H)
    (hv : card (free u v) = 7)
    (he : countIn H (free u v) ≤ countIn R (free u v))
    (hu : card (universalSet H (free u v)) = 1)
    (ht : card (highOrdinary H (free u v) 3) = 2) : HasRainbowCopy c F := by
  let S := free u v
  let L := ordinarySet H S
  have h1 : (fun x => L x ∧ 2 ≤ degreeIn H L x) = highOrdinary H S 3 := by
    funext x
    apply propext
    unfold highOrdinary
    change _ ↔ L x ∧ _
    refine and_congr_right fun hx => ?_
    rw [ordinaryDegree hx]
    unfold L S; rw [hu]; omega
  have h2' : card (fun x => L x ∧ 2 ≤ degreeIn H L x) = 2 := by rw [h1];exact ht
  have hh : ∀ x y, L x → L y → 2 ≤ degreeIn H L x → 2 ≤ degreeIn H L y → x ≠ y → adj H x y := by
    intro x y hx hy dx dy hne
    exact highLink (i:=3) hc hv (by rw [←h1];exact ⟨hx,dx⟩)
      (by rw [←h1];exact ⟨hy,dy⟩) hne
  obtain ⟨P,hp,hl⟩ := sevenThinPath h2' hh
  obtain ⟨z,hz⟩ := cardPos (S:=universalSet H S) (by unfold S;omega)
  have hi : inside L S := diff_in _ _
  have hP : pathOn R S P := by
    apply forgetPath (S:=S)
    rw [unchangedEdges hg he]
    exact restrictPath (pathWiden hp hi)
  have hne : z ∉ P := fun h => (hp.2.2.1 _ h).2 hz
  apply packsSeven hr h2 h3 hs hP hl hz.1 hne hi
  · have := cardAfter L (verts P)
    have hL := cardOrdinary H S
    rw [cardList hp.2.1] at this
    unfold L S at *
    omega
  intro x hx
  exact equalityCount hg he hz.1 hx.1 ((universalFull H S) _ _ hz hx)

end
end MixedForest
