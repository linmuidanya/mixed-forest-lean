import MixedForest.OddMiddle

/-! # The exceptional low indices on seven and eight rows -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem cliqueInside (hc : clique G A) (hb : inside B A) : clique G B :=
  fun e h => hc e ⟨hb _ h.1,hb _ h.2⟩

theorem cliqueFrom (hc : clique G A) (hx : A x) (ha : 3 ≤ card A) :
    ∃ P, pathOn G A P ∧ P.head? = some x ∧ P.length = card A := by
  apply denseStart hx ha
  have h : chooseTwo (card A) ≤ countIn G A := by
    rw [←cliqueCount]
    exact monoSize (fun _ he => ⟨hc _ he,he⟩)
  omega

theorem lowJoin (ha : inside A S) (hb : inside B S)
    (ha' : card A=i) (hs : card S = i+5) (hb' : card B = 6)
    (hd : ∀ x, A x → degreeIn G S x ≤ i-1)
    (he : ∀ x, B x → degreeIn G S x ≤ 4)
    (hk : 10 + (i-1)*i ≤ countIn G S) :
    clique G (diffV S A) ∧ fullCut G A (diffV S B) := by
  have hp := cardSubtract ha
  have ht : card (diffV S A) = 5 := by omega
  have hk' : chooseTwo (card (diffV S A)) + (i-1)*card A ≤ countIn G S := by
    rw [ht,ha']; exact hk
  obtain ⟨h0,h1,h2⟩ := priceAtEquality ha hd hk'
  refine ⟨h1,?_⟩
  intro x y hx hy
  apply intoFull _ hy
  have hsub : inside (neighbors (induced G S) x) (into G (diffV S B) x) := by
    intro z hz
    obtain ⟨h3,_,h4⟩ := indAdj.mp hz
    have hn : ¬A z := fun h => noEdges h0 hx h h3
    refine ⟨⟨h4,fun hz => ?_⟩,h3⟩
    have h5 := coreCliqueMin (x:=z) (X:=diffV S A) ⟨h4,hn⟩ h1
    have h6 := degreeDiff G ha h4 hn
    have h7 : 0 < card (into G A z) :=
      List.length_pos_of_mem ((vertexMem (v:=x)).mpr ⟨hx,adjSym h3⟩)
    have h8 := he z hz
    omega
  have h3 : degreeIn G S x ≤ card (into G (diffV S B) x) := cardMono hsub
  have := h2 x hx
  have := cardSubtract hb
  omega

theorem lowJoinPaths (ha : inside A S) (hu : inside U S) (hc : clique G (diffV S A))
    (hh : fullCut G A U) (hi : i=2 ∨ i=3) (hsize : card S=i+5)
    (ha' : card A=i) (hu' : card U=i-1) :
    ∃ P Q, pathOn G S P ∧ pathOn G S Q ∧ apart (verts P) (verts Q) ∧
      P.length=3 ∧ Q.length=i+2 := by
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts (A:=A) (by omega)
  obtain ⟨z,hz⟩ := cardPos (S:=U) (by omega)
  have hp := path3 (ha _ hx) (hu _ hz) (ha _ hy) (hh _ _ hx hz) (hh.symm _ _ hz hy) hxy
  have hz' : diffV S A z := ⟨hu _ hz, fun h => hh.apart _ h hz⟩
  let X := without (diffV S A) z
  have h1 : card X=4 := by
    have := removeOneCard hz'
    have := cardSubtract ha
    unfold X; omega
  have hX : inside X S := fun _ h => h.1.1
  have h2 : apart (verts [x,z,y]) X := by
    intro a h hg
    change a ∈ [x,z,y] at h
    simp at h
    rcases h with rfl|rfl|rfl
    · exact hg.1.2 hx
    · exact hg.2 rfl
    exact hg.1.2 hy
  have hcl : clique G X := cliqueInside hc (fun _ h => h.1)
  rcases hi with rfl|rfl
  · obtain ⟨a,ha⟩ := cardPos (S:=X) (by omega)
    obtain ⟨P,hP,_,hl⟩ := cliqueFrom hcl ha (by omega)
    exact ⟨_,_,hp,pathWiden hP hX,fun _ h h' => h2 _ h (hP.2.2.1 _ h'),rfl,by omega⟩
  have := removeOneCard hz
  obtain ⟨a,ha''⟩ := cardPos (S:=without U z) (by omega)
  have haX : X a := ⟨⟨hu _ ha''.1,fun h => hh.apart _ h ha''.1⟩,ha''.2⟩
  obtain ⟨P,hP,hP',hl⟩ := cliqueFrom hcl haX (by omega)
  have := removeOneCard hx
  have := removeOneCard (x:=y) (X:=without A x) ⟨hy,hxy.symm⟩
  obtain ⟨b,hb⟩ := cardPos (S:=without (without A x) y) (by omega)
  have hq := pathPrepend (pathWiden hP hX) hP' (hh _ _ hb.1.1 ha''.1)
    (ha _ hb.1.1) (fun h => (hP.2.2.1 _ h).1.2 hb.1.1)
  refine ⟨_,_,hp,hq,?_,rfl,by simp;omega⟩
  intro t ht ht'
  rcases List.mem_cons.mp ht' with rfl|h
  · change t ∈ [x,z,y] at ht
    simp [hb.1.2,hb.2,adjNe (hh _ _ hb.1.1 hz)] at ht
  exact h2 _ ht (hP.2.2.1 _ h)

theorem belowMiddle (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (hi : i=2 ∨ i=3) (hs : F.sum = i+7)
    (hm : card (free u v) = i+5)
    (hk : chooseTwo (i+4)+2+spanExtra F ≤ UsesColors c)
    (ha : inside A (free u v)) (ha' : card A=i)
    (hb : inside B (free u v)) (hb' : card B=6)
    (hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1)
    (he : ∀ x, B x → degreeIn R (free u v) x ≤ 4) : HasRainbowCopy c F := by
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have ht := cardSubtract ha
  have hp := hr.price trivial (ha _ hx)
  have hh := hd _ hx
  have hh' := lowCharge ha hd
  have h1 := countCap R (diffV (free u v) A)
  rw [show card (diffV (free u v) A) = 5 by omega] at h1
  change _ ≤ 10 at h1
  rw [ha'] at hh'
  have hb'' : 10+(i-1)*i + spanExtra F ≤ countIn R (free u v) := by
    rcases hi with rfl|rfl
    · change 15+2+_ ≤ _ at hk
      omega
    change 21+2+_ ≤ _ at hk
    omega
  have h3 := spanHasThree (F:=F) (by omega)
  obtain ⟨hc,hf⟩ := lowJoin ha hb ha' hm hb' hd he (by omega)
  have := cardSubtract hb
  obtain ⟨P,Q,hP,hQ,hpq,hl,hq⟩ :=
    lowJoinPaths ha (diff_in _ B) hc hf hi hm ha' (by omega)
  exact threePack hr.full hr.pair hP hQ hpq h2 h3 (by decide) hl (by omega)

end
end MixedForest
