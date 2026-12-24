import MixedForest.RimBounds

/-! # Two representative attachments to the ends of a segment -/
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


theorem rotateRing (hc : cycleOn G (allV n) (P++Q)) :
    cycleOn G (allV n) (Q++P) := by
  by_cases hp : P=[]
  · simpa [hp] using hc
  by_cases hq : Q=[]
  · simpa [hq] using hc
  have hu := List.getLast?_eq_some_getLast hp
  have hv := List.head?_eq_some_head hq
  obtain ⟨hR,h₁,h₂⟩ := rotateCut hc hu hv
  exact kpClose hR h₁ h₂ (dcBoundary (openCycle hc).1 hu hv)
    (by have := hc.1;rw [List.length_append] at this ⊢;omega)

theorem openTailClosed (hr : rep c G) (hc : cycleOn G (allV n) C)
    (hx : x∉C) (hy : y∉C) (hne : x≠y) (hd : 2≤card (into G (verts C) x))
    (hs : NoString c (C.length+2)) :
    ∃ H P, rep c H ∧ TailOpening G H C P x y ∧ cycleOn G (allV n) P := by
  obtain ⟨e,he⟩ := pairExists hne
  obtain ⟨g,hg,hu⟩ := hr.2 e
  have hm : e∈edgeBetween x y := by simp [he]
  have hh := pairOnRim hr hc hx hy hne hd hs hm hg hu
  have hr' : cycleOn (cycleGraph C) (allV n) C :=
    ⟨hc.1,hc.2.1,hc.2.2.1,fun _ h => h⟩
  obtain ⟨P,i,j,hP,hq,h₁,h₂,he'⟩ := openAtEdge hr' hh
  have hl : 3≤P.length := hq.length_eq ▸ hc.1
  have hpg : pathOn G (allV n) P :=
    ⟨hP.1,hP.2.1,hP.2.2.1,fun _ h' => hc.2.2.2 _ (hP.2.2.2 _ h')⟩
  refine ⟨swapIn c G e,P,exchange hr e,⟨⟨hP.1,hP.2.1,hP.2.2.1,?_⟩,hq,
    ⟨e,hm,.inl rfl⟩,fun _ => preserveOutside hr hg hu hh hx,
    fun _ => preserveOutside hr hg hu hh hy,hP.2.2.2⟩,kpClose hpg h₁ h₂ ⟨g,he',hg⟩ hl⟩
  intro a ha
  have hs := hpg.2.2.2 _ ha
  exact .inr ⟨hs,fun h' => endNotAdjacent hP.2.1 hl h₁ h₂ he'
    (repInject hr.1 hs hg (h'.trans hu.symm) ▸ ha)⟩

theorem twoFixed (hp : cycleOn G (allV n) (P++Q))
    (hx : x∉P++Q) (hy : y∉P++Q) (hne : x≠y)
    (hl : P.head? = some i) (hr : P.getLast? = some j)
    (ha : adj G x i) (hb : adj G y j)
    (hu : J.sum=P.length+2) (hv : F.sum=Q.length) :
    Packs G (allV n) (J++F) := by
  have h₀ := (openCycle hp).1
  have h₁ := linkSplit h₀.2.2.2
  obtain ⟨hd₁,hd₂,ht⟩ := List.nodup_append.mp h₀.2.1
  simp only [List.mem_append,not_or] at hx hy
  have hP : pathOn G (allV n) P :=
    ⟨by intro h;subst P;simp at hl,hd₁,fun _ _ => trivial,h₁.1⟩
  have hQ := pathSnoc (pathPrepend hP hl ha trivial hx.1)
    ((List.getLast?_cons_of_ne_nil hP.1).trans hr) (adjSym hb) trivial
    (by simp [Ne.symm hne,hy.1])
  have ha := Packs.segment hQ.2.2.2 hQ.2.1 (F:=J) (by simp [hu, Nat.add_assoc])
  have hb := Packs.segment h₁.2 hd₂ hv.symm
  apply Packs.mono (ha.append hb ?_) (fun _ _ => trivial)
  intro z hz h'
  simp [verts] at hz
  rcases hz with rfl|h|rfl
  · exact hx.2 h'
  · exact ht z h z h' rfl
  · exact hy.2 h'

def GapBlocked (A B : VSet n) (k : Nat) (P : WalkList n) :=
  ∀ L Q R : WalkList n, P=L++Q++R → Q.length+2=k →
    ∀ i j, Q.head?=some i → Q.getLast?=some j → ¬(A i ∧ B j)

theorem GapBlocked.right (h : GapBlocked A B k (P++Q)) : GapBlocked A B k Q := by
  intro L U R hq hh
  exact h (P++L) U R (by simp [hq]) hh

theorem blockEnds {F' : List Nat} (hr : rep c G) (ha : ¬HasRainbowCopy c F)
    (hp : cycleOn G (allV n) P) (hL : P.length+2=F.sum)
    (hx : x∉P) (hy : y∉P) (hne : x≠y)
    (hs : ∀ i, A i → adj G x i) (ht : ∀ j, B j → adj G y j)
    (hF : F.Perm (J++F')) (hl : J.sum=k) :
    GapBlocked A B k P := by
  intro L Q R hq hh i j hi hj he
  subst P
  rw [List.append_assoc] at hp hx hy
  have hc := rotateRing hp
  rw [List.append_assoc] at hc
  simp only [List.mem_append] at hx hy
  have hv := perm_total hF
  simp only [List.length_append,List.sum_append] at hv hL
  exact ha (((twoFixed hc (x:=x) (y:=y) (by simp only [List.mem_append];grind)
      (by simp only [List.mem_append];grind) hne hi hj (hs _ he.1) (ht _ he.2)
      (J:=J) (F:=F') (by omega) (by rw [List.length_append];omega)).perm hF.symm).rainbowCopy hr)

end
end MixedForest
