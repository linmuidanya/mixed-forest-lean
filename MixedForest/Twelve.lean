import MixedForest.ResidualArcs

/-! # Boundary tails at order twelve with a genuine pair -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {C P : WalkList n} {f : Fin n → Fin n}

theorem lockedThree (hp : pathOn G S P)
    (hu : P.head?=some x) (hv : P.getLast?=some y) (hl : P.length=3)
    (hm : pinned G S x 3) (hn : pinned G S y 3)
    (hd : 2≤degreeIn G S y) :
    ∀ z∈P, ∀ u, S u → u∉P → ¬adj G z u := by
  have h : adj G y x := by
    have hh := pathTerm.endDegree hp hu hv (by rw [hl];exact hm)
    exact (fullOfDegree (S:=verts P) (List.mem_of_getLast? hv : verts P y)
      (by rw [cardList hp.2.1];omega)).2 _ (List.mem_of_head? hu) (by
        have ht : pathTerm G S x 3 y := ⟨_,hp,hu,hv,hl⟩
        exact (ht.ne (by decide)).symm)
  rcases P with _|⟨a,_|⟨b,_|⟨d,_|⟨e,T⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at hl <;> try omega
  simp at hu hv;subst a;subst d
  obtain ⟨he,h'⟩ := headAdj hp
  obtain ⟨he',-⟩ := headAdj h'
  have hx : S x := hp.2.2.1 _ (by simp [verts])
  have hb : S b := hp.2.2.1 _ (by simp [verts])
  have hy : S y := hp.2.2.1 _ (by simp [verts])
  intro z hz u hh hn' he''
  simp at hz hn'
  rcases hz with rfl|rfl|rfl
  · exact (by decide : ¬4≤3) (hn _
      (path4 hy hb hx hh (adjSym he') (adjSym he) he'' (adjNe h) (Ne.symm hn'.2.2) (Ne.symm hn'.2.1)) rfl)
  · exact (by decide : ¬4≤3) (hm _
      (path4 hx hy hb hh (adjSym h) (adjSym he') he'' (adjNe he) (Ne.symm hn'.1) (Ne.symm hn'.2.2)) rfl)
  · exact (by decide : ¬4≤3) (hm _
      (path4 hx hb hy hh he he' he'' (adjNe h).symm (Ne.symm hn'.1) (Ne.symm hn'.2.1)) rfl)

theorem tailLeavesPair (hr : rep c G) (hf : IsMixed F) (h₂ : 2∈F)
    (hN : F.sum=12) (hn : 12≤n)
    (hc : cycleOn G (allV n) C) (hl : C.length=9)
    (hx : outside (verts C) x) (hy : outside (verts C) y) (he : adj G x y)
    (ha : hasRoot G (verts C) x)
    (hm : pinned G (outside (verts C)) x 2) (ho : pinned G (outside (verts C)) y 2)
    (hd : ∀ z, 4≤deg G z) : HasRainbowCopy c F := by
  apply Classical.byContradiction;intro hbad
  have hp := path2 hx hy he
  obtain ⟨u,hu,hxy,h₀⟩ := outsideAfter hr hf h₂ hbad hc ha hp rfl
    (by simp;omega) (by simp;omega) (by
      intro z hz v hv hn'
      simp at hz hn';rcases hz with rfl|rfl
      · exact lockedTwo hy hx (adjSym he) ho hv hn'.2
      exact lockedTwo hx hy he hm hv hn'.1) hd
  have hv := combineSupport hc (show hasRoot G (verts C) u from cardPos
    (S:=into G (verts C) u) (by omega)) (singletonOn (S:=outside (verts C)) hu) rfl
  have hi := afterRootIndependent hr hf h₂ hbad hv (by simp;omega)
  simp at hxy
  exact hi x y (fun ht => ht.elim hx (fun h => hxy.1 (List.mem_singleton.mp h).symm))
    (fun ht => ht.elim hy (fun h => hxy.2 (List.mem_singleton.mp h).symm)) he

theorem twelveTails (hr : rep c G) (hf : IsMixed F) (h₂ : 2∈F)
    (hF : contained F [5,7]) (hN : F.sum=12) (hn : 12≤n)
    (hc : connected G (allV n)) (hd : ∀ z, 4≤deg G z)
    (h : Orbit G (allV n) C f) (hl : 8≤C.length)
    (ht : ¬noCross G (outside (verts C)) (outside (verts C))) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction;intro ha
  have hno : ¬hasPath G (allV n) 12 := fun hh =>
    ha ((Packs.fromLong hh (by omega) (by omega)).rainbowCopy hr)
  obtain ⟨x,y,l,hm,hx,hp,hmax⟩ := rootLongest hc
    (by rw [cardList h.best.1.2.1];omega) ht
  have hlen : C.length+l<12 := by
    obtain ⟨P,hP,hq⟩ := cycleAppend h.best.1 hx hp
    exact Nat.lt_of_not_ge fun h => hno (pathLengthDown hP (by decide) (by omega))
  have dy := hp.degree (hmax x hx)
  have ey := upperDegreeSplit G (S:=verts C) hp.mem
  have hy := hd y
  have hy' : hasRoot G (verts C) y := cardPos (S:=into G (verts C) y) (by omega)
  have dx := hp.flip.degree (hmax y hy')
  have ex := upperDegreeSplit G (S:=verts C) hp.flip.mem
  have hx' := hd x
  have h₀ := hp.flip.mem
  have h₁ := hp.mem
  obtain ⟨P,hP,hu,hv,rfl⟩ := hp
  obtain ⟨h₃,h₄⟩ := h.tailLengths (by omega) (pathWiden hP (fun _ _ => trivial)) hP.2.2.1 hu hv hm
  by_cases hh : P.length=2
  · have he : adj G x y := by
      rcases P with _|⟨a,_|⟨b,_|⟨d,T⟩⟩⟩ <;> simp at hh hu hv <;> try omega
      subst a;subst b;exact (headAdj hP).1
    exact ha (tailLeavesPair hr hf h₂ hN hn h.best.1 (by omega) h₀ h₁ he hx
      (hh ▸ hmax _ hx) (hh ▸ hmax _ hy') hd)
  have hv' := h₄ (by omega)
  have hl' : P.length=3 := by omega
  obtain ⟨u,ht,hU,hk⟩ := outsideAfter hr hf h₂ ha h.best.1 hx hP hu (by omega) (by omega)
    (lockedThree hP hu hv hl' (hl' ▸ hmax _ hx) (hl' ▸ hmax _ hy') (by omega)) hd
  obtain ⟨a,ha',hxa⟩ := hx
  have hu' : inside (into G (verts C) u) (verts C) := fun _ hv => hv.1
  rcases h.coverAt hu' (fun _ hv hh => h.banNext (by omega) trivial ht hv hh.2)
    (by omega) ha' with h1|h1
  · exact ha (rainbowContain hF (sharedThree hr h.best.1 ha' hP hu hxa ht hU h1.2 (by omega) hl'))
  obtain ⟨Q,hq,hq'⟩ := h.adjacentTails ha' hP hu hxa ht hU h1.2
  exact hno ⟨_,hq,by omega⟩

end
end MixedForest
