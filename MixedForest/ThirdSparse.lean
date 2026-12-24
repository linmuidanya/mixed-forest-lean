import MixedForest.ThirdPrice

/-! # The sparse exterior at circumference six -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}


theorem scarcePairs (h : OneNeighbor G A) (hg : 2≤countIn G A) :
    ∃ i j u v, A i ∧ A j ∧ A u ∧ A v ∧ adj G i j ∧ adj G u v ∧
      u≠i ∧ u≠j ∧ v≠i ∧ v≠j := by
  have h₀ : ¬noCross G A A := fun ha => by have := ha.insideZero;omega
  unfold noCross at h₀
  simp only [Classical.not_forall,not_not] at h₀
  obtain ⟨i,j,hi,hj,he⟩ := h₀
  rw [matchedEdgeCount h hi hj he] at hg
  have h₁ : ¬noCross G (without (without A i) j) (without (without A i) j) :=
    fun ha => by have := ha.insideZero;omega
  unfold noCross at h₁
  simp only [Classical.not_forall,not_not] at h₁
  obtain ⟨u,v,hu,hv,hf⟩ := h₁
  exact ⟨i,j,u,v,hi,hj,hu.1.1,hv.1.1,he,hf,hu.1.2,hu.2,hv.1.2,hv.2⟩

theorem pairOfPaths (hp : pathOn G S P) (hq : pathOn G T Q)
    (hd : apart (verts P) (verts Q)) :
    Packs G (allV n) [P.length,Q.length] := by
  have hp' : pathOn G (verts P) P := ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩
  have hq' : pathOn G (verts Q) Q := ⟨hq.1,hq.2.1,fun _ h => h,hq.2.2.2⟩
  exact (Packs.cons hp' rfl (Packs.single hq' rfl) hd).mono fun _ _ => trivial

theorem twoTailsFourFive (h : OneNeighbor G (active G S))
    (ha : 2≤countIn G (active G S)) (hc : clique G S) (hs : 6≤card S) :
    Packs G (allV n) [5,4] := by
  obtain ⟨i,j,u,v,⟨hi,x,hx,hix⟩,hj,⟨hu,y,hy,huy⟩,hv,hij,huv,hu₁,hu₂,hv₁,hv₂⟩ :=
    scarcePairs h ha
  obtain ⟨hj,_⟩ := hj
  obtain ⟨hv,_⟩ := hv
  have h₀ := adjNe hij
  have h₁ := adjNe huv
  have h' := removeOneCard hx
  by_cases hxy : x=y
  · subst y
    have hp := pathPrepend
      (path4 (S:=allV n) trivial trivial trivial trivial hix (adjSym huy) huv hu₁.symm
        hv₁.symm (by grind)) rfl (adjSym hij) (by trivial) (by simp;grind)
    have hf : clique G (without S x) := cliqueInside hc (fun _ h => h.1)
    obtain ⟨a,ha⟩ := cardPos (show 0<card (without S x) by omega)
    obtain ⟨P,hP,_,hL⟩ := cliqueFrom hf ha (by omega)
    obtain ⟨Q,hQ,hq⟩ := pathLengthDown hP (by decide : 0<4) (by omega)
    have hA := pairOfPaths hp hQ (by
      intro a ha he;have ha' := hQ.2.2.1 a he
      simp [verts] at ha
      have := ha'.1;have := ha'.2;grind)
    rw [hq] at hA
    exact hA
  have h₀' : without S x y := ⟨hy,Ne.symm hxy⟩
  have h₂ := removeOneCard h₀'
  obtain ⟨a,ha⟩ := cardPos (show 0<card (without (without S x) y) by omega)
  have h₃ := removeOneCard ha
  obtain ⟨b,d,hb,hd,hbd⟩ := twoVerts (show 2≤card (without (without (without S x) y) a) by omega)
  obtain ⟨⟨ha,hax⟩,hay⟩ := ha
  obtain ⟨⟨⟨hb,hbx⟩,hby⟩,hba⟩ := hb
  obtain ⟨⟨⟨hd,hdx⟩,hdy⟩,hda⟩ := hd
  have hp := pathPrepend
    (path4 (S:=allV n) trivial trivial trivial trivial hix (adjClique hc hx ha hax.symm)
      (adjClique hc ha hb hba.symm) (by grind) (by grind) hbx.symm)
    rfl (adjSym hij) (by trivial) (by simp;grind)
  have hq := path4 (S:=allV n) trivial trivial trivial trivial (adjSym huv) huy
    (adjClique hc hy hd hdy.symm) (by grind) (by grind) (by grind)
  exact pairOfPaths hp hq (by
    intro z hz ht;simp [verts] at hz ht;grind)


theorem ThirdCase.first (h : ThirdCase c F 1 b η 𝒯 G C x f p w μ) : b≤p := by
  apply Classical.byContradiction;intro hb
  obtain ⟨hp,hb₂,hw,hm,hu⟩ := h.low (by omega)
  have hs := h.space
  have hl : C.length=6 := by omega
  have hh : card (verts C)=6 := by omega
  have hc : clique G (verts C) := cliqueOfEdges (by
    have hh := missingEq G (verts C)
    rw [←h.loss] at hh;omega)
  have hcost := h.toShortWindow.account h.length
  have hmax := contactsMax (G:=G) (A:=active G (verts C)) (B:=verts C)
    (k:=1) (fun _ ha => ha.1) (fun _ ha => Nat.le_trans (h.cap ha.1) hp)
  have he := partCliqueBound G (verts C)
  rw [hh,show chooseTwo 6=15 by decide] at he
  have hg := twoTailsFourFive (h.toShortWindow.shallow h.length).matching (by omega) hc (by omega)
  obtain ⟨R,hr,hi⟩ := extendRainbow h.repr.2.1
  exact h.avoids (((hg.perm (h.toNoPairCase.twoBudgetForm hb₂).1.symm).lift hi).rainbowCopy hr)

end
end MixedForest
