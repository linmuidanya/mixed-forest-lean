import MixedForest.MainPeel

/-! # Paying for a joining color and counting the remaining components -/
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

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}


theorem reachCycle (hc : hasCycle G U (card U)) (hh : inside U B)
    (hx : U x) (hw : card B<2*card U) (hp : cycleOn G B C) :
    ∃ P, pathOn G B P ∧ P.head?=some x ∧ C.length≤P.length := by
  have hs : 0<card U := by have := removeOneCard hx;omega
  obtain ⟨Q,hq,ht,hl⟩ := pathOrder hc hx hs (Nat.le_refl _)
  by_cases h : C.length≤card U
  · exact ⟨_,pathWiden hq hh,ht,by omega⟩
  have hi : ∃ y,U y ∧ y∈C := by
    apply Classical.byContradiction;intro hn
    have hd : apart U (verts C) := fun i hi hj => hn ⟨_,hi,hj⟩
    have h₀ := cardMono (show inside (unionV U (verts C)) B from
      fun i h => h.elim (hh i) (hp.2.2.1 i))
    rw [sizeDisjoint hd,cardList hp.2.1] at h₀;omega
  obtain ⟨y,hy,hc⟩ := hi
  have hcon := pathVertexConnected (pathWiden hq (T:=allV n) (by simp [inside,allV]))
  rw [equalSupport hq.2.2.1 (by rw [cardList hq.2.1,hl])] at hcon
  obtain ⟨D,hd,ha,hb⟩ := hcon.2 x y hx hy
  obtain ⟨R,hr,hR,hs,hi⟩ := pathToCycle (cycleWiden hp (fun _ _ => trivial)) hc D hd hb
  exact ⟨R,⟨hr.1,hr.2.1,fun x hx => (hi x hx).elim (hp.2.2.1 _) (fun h => hh _ (hd.2.2.1 _ h)),
    hr.2.2.2⟩,hR.trans ha,hs⟩
variable {s : Nat}
namespace CoreJoin
variable (h : CoreJoin c F q b η k s w G U W R L u v)
include h

theorem joinOrder (hx : L x) (hq : pathOn R (diffV (free u v) L) Q) (hy : Q.head?=some y)
    (hp : pathOn (EvenForest.discard c R [col c x y]) L P) (he : P.head?=some x) :
    P.length+Q.length≤k+2 := by
  have hout := hq.2.2.1 y (by cases Q <;> simp at hy ⊢;simp [hy,verts])
  have hn : x≠y := fun hh => hout.2 (hh ▸ hx)
  obtain ⟨T,hT,ht,h₀⟩ := prescribe h.saved.full (L:=[(x,y)]) (by simpa) (by simp)
  have ha := ht (x,y) (by simp)
  have h₁ := pathLift hp h₀
  have h₂ : pathOn T (diffV (free u v) L) Q := by
    apply keepPath hq
    intro e hh
    exact h₀ _ ⟨hh.1,by simpa [shade] using h.saved.clean _ _ hx hout e hh⟩
  have hj := joinedPath (pathReverse h₁) h₂ (List.getLast?_reverse.trans he) hy ha
    (fun _ hl hm => hm.2 hl) (S:=allV n) (by simp [inside,allV]) (by simp [inside,allV])
  have hF := h.kept.order
  have := (noStringOf h.kept.mixed h.kept.avoids).short (by omega) hT.1 hj
  simp only [List.length_append,List.length_reverse] at this
  omega

theorem pathBounds {j₀ : Nat} (hh : MainPeel R U L B k j₀)
    (hq : pathOn R (diffV (free u v) L) Q) (hy : Q.head?=some y) :
    Q.length+card U≤k+2 ∧ 2*countIn R B + Q.length*(card B-1)≤(k+2)*(card B-1)+2 := by
  have hl := h.kept.lower
  obtain ⟨hs,_,hk,hp,_⟩ := keptNumbers h.kept.many h.kept.budget h.kept.index h.kept.level
  have hd := cardMono hh.retain
  have hb := hh.sum
  obtain ⟨x,hx⟩ := cardPos (S:=U) (by omega)
  let i := col c x y
  have hc := h.staysCyclic i
  obtain ⟨P,hP,hx',hL⟩ := pathOrder hc hx (by omega : 1≤card U) (Nat.le_refl _)
  have hn := h.joinOrder (h.saved.contains x hx) hq hy
    (pathWiden hP h.saved.contains) hx'
  have hcycle (C) (hC : cycleOn (EvenForest.discard c R [i]) B C) : C.length≤k+2-Q.length := by
    obtain ⟨P,hP,hx',hh'⟩ := reachCycle hc hh.retain hx (by omega) hC
    have := h.joinOrder (h.saved.contains x hx) hq hy (pathWiden hP hh.outer) hx'
    omega
  have hG := egCycleBound (by omega : 2≤k+2-Q.length) (by omega : 0<card B) hcycle
  have hpr := discardLoss h.saved.full.1 B [i];simp at hpr
  have he : (k+2-Q.length)*(card B-1)+Q.length*(card B-1)=(k+2)*(card B-1) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_sub,Nat.mul_one] at he
  refine ⟨by omega,?_⟩
  omega


theorem offPrice {j₀ : Nat} (hh : MainPeel R U L B k j₀)
    (hX : X=diffV (free u v) L) (hw : card X=t)
    (hμ : μ+countIn R B=chooseTwo (card B)) :
    2*countIn R X+card U*t ≤ (k+1)*t ∧
    2*(card B-1)*countIn R X ≤ ((j₀+1)*(card B-1)+2*(μ+1))*t := by
  subst X t
  let X := diffV (free u v) L
  have hl := h.kept.lower
  have hs := h.kept.level
  have hq := h.kept.many
  have hd := cardMono hh.retain
  have hb := hh.sum
  by_cases hx : card X=0
  · have hc := countCap R X
    rw [hx,show chooseTwo 0=0 from rfl] at hc
    unfold X at *
    simp [hx,show countIn R (diffV (free u v) L)=0 by omega]
  obtain ⟨z,hz⟩ := cardPos (S:=X) (by omega)
  obtain ⟨_,_,_,⟨Q,hQ,hy,_,rfl⟩,hm⟩ := longestEnds R hz
  obtain ⟨hr,hc⟩ := h.pathBounds hh hQ hy
  have hu := egPathBound hm
  have h₁ := Nat.mul_le_mul_right (card X) hr
  have ht : card B*(card B-1)=2*chooseTwo (card B) := by
    have := twiceChoose (card B)
    rw [Nat.mul_sub,Nat.mul_one];omega
  have hi := congrArg (·*(card B-1)) hb
  have h₂ : Q.length*(card B-1)≤(j₀+2)*(card B-1)+2*(μ+1) := by
    rw [Nat.add_mul] at hi
    rw [Nat.add_mul] at hc ⊢
    omega
  have h₃ := Nat.mul_le_mul_right (card X) h₂
  have h₄ := Nat.mul_le_mul_left (card B-1) hu
  change 2*countIn R X+card U*card X ≤ _ ∧ _
  unfold X at *
  constructor <;> grind


end CoreJoin

end
end MixedForest
