import MixedForest.RichLists

/-! # Applying the terminal ordering to a row histogram -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

namespace Launch
variable (h : Launch G A S K B F J m q)
include h

theorem mergeActual (hx : inside X (diffV A B)) (hm : card X=m)
    (hu : apart X U) (hw : Armed G B U W X)
    (hw' : inside W S) (hv : inside V S) (hd : apart W V)
    (hodd : ∀ Z,apart Z A → q≤card Z →
      Planned G A S U V (unionV Z (diffV (diffV A B) X)) (emptyRows n)
        F (matchingBudget F+q) (2*q))
    (ht : ∀ i,A i → 2≤card (into G S i))
    (he : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → 2≤card (shared G S i j))
    (price : Roomy G A S (card A+q) (2*q)) :
    copyIn G (F++J) := by
  have ha := h.separate
  have hb := h.heads
  obtain ⟨Y,hy,hl⟩ := smallerSet (A:=S) (k:=card B) (by have :=h.floor;omega)
  have hy' : apart Y A := fun _ h h' => ha _ h' (hy _ h)
  have hz : apart (diffV S Y) A := fun _ h h' => ha _ h' h.1
  have hg := cardSubtract hy
  have hi := hodd _ hz (by have :=h.floor;omega)
  have hf := h.fixed.fill ha h.reserve hb (fun i hi => (hx i hi).1)
    (fun i hi h' => (hx i h').2 hi) hu hm hy' (by omega) hw
  have hj : apart (unionV (diffV S Y) (diffV (diffV A B) X)) (unionV Y (unionV B X)) := by
    rintro i (hi|hi) (hj|hj|hj)
    · exact hi.2 hj
    · exact hz _ hi (hb _ hj)
    · exact hz _ hi (hx _ hj).1
    · exact hy' _ hj hi.1.1
    · exact hi.1.2 hj
    exact hi.2 hj
  have hh := Planned.append ha hi hf (fun i h h' => hd i h' h) hj
    (fun _ h => False.elim h) (fun i hh => hh.elim (fun h => False.elim h) (h.reserve i))
  have hk := h.budget
  rw [Nat.add_zero,show matchingBudget F+q+(card B+m)=card A+q by omega] at hh
  exact hh.byRows (fun i h => h.elim (hv i) (hw' i)) h.floor.2.2 ht he price

end Launch

theorem Launch.byRows (h : Launch G A S K B F J m q) (hq' : 2≤q)
    (hf : ∀ i,A i → 2≤card (into G S i))
    (hc : ∀ i,A i → HasMate G S (without (diffV A B) i) i)
    (price : Roomy G A S (card A+q) (2*q)) :
    copyIn G (F++J) := by
  have hl := h.floor
  have hq := h.positive
  have hN := h.number
  have hh := h.budget
  have ha := h.separate
  have hb := cardSubtract h.heads
  obtain ⟨x,hx,hgood⟩ := price.center (by omega) (by omega)
  have hp := hc _ hx
  let U : VSet n := fun i => i=x
  have ht : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → 2≤card (shared G S i j) := hgood
  by_cases he : B x
  · have hg : Armed G B U S (diffV A B) :=
      ⟨fun i j _ _ hi hj => Eq.trans hi (Eq.symm hj),by
        intro i _ hi _;change i=x at hi;subst i
        exact hp.more (fun _ h => h.1)⟩
    obtain ⟨X,hi,hX,hw⟩ := splitMate hg (show m≤card (diffV A B) by omega)
    refine h.mergeActual (V:=emptyRows n) hi hX ?_ hw (fun _ h => h)
      (fun _ h => False.elim h) (fun _ _ h => h) ?_ hf ht price
    · intro i h he';change i=x at he';subst i
      exact (hi _ h).2 he
    intro Z hz hzz
    have h₀ := cardSubtract hi
    rw [←hN]
    apply ordinaryFree ha h.odds (fun _ h => h.1.1) (by omega) hz (by omega)
    refine ⟨fun _ _ _ _ he he' => Eq.trans he (Eq.symm he'),?_⟩
    intro i hi he';change i=x at he';subst i
    exact False.elim (hi.1.2 he)
  obtain ⟨y,hy,r,hr⟩ := hp
  have ht' : inside (without (diffV A B) x) (diffV A B) := fun _ h => h.1
  have hx' : diffV A B x := ⟨hx,he⟩
  have := removeOneCard hx';have :=removeOneCard hy
  obtain ⟨X,hX,hm⟩ := smallerSet (A:=without (without (diffV A B) x) y)
    (k:=m) (by omega)
  have hi : inside X (diffV A B) := fun _ h => (hX _ h).1.1
  have hw : Armed G B U (emptyRows n) X :=
    ⟨fun _ _ _ _ h h' => Eq.trans h (Eq.symm h'),fun i h hu => False.elim (he ((show i=x from hu) ▸ h))⟩
  refine h.mergeActual hi hm (fun _ h => (hX _ h).1.2) hw (fun _ h => False.elim h)
    (fun _ h => h) (fun _ h => False.elim h) ?_ hf ht price
  intro Z hz hzz
  have h₀ := cardSubtract hi
  rw [←hN]
  apply ordinaryFree ha h.odds (fun _ h => h.1.1) (by omega) hz (by omega)
  refine ⟨fun _ _ _ _ he he' => Eq.trans he (Eq.symm he'),?_⟩
  intro i _ hi' _
  change i=x at hi';subst i
  exact ⟨y,⟨⟨hy.1,fun h => (hX y h).2 rfl⟩,hy.2⟩,r,hr⟩


/-- Every hub still has two choices for its neighbor, so one prescribed
   entrance cannot block the placement of a terminal. -/
def TwoPartners (G : Graph n) (A S : VSet n) :=
  ∀ i,A i → ∀ j,A j → HasMate G S (without (without A j) i) i

theorem mateBySize (hz : S z)
    (he : adj G i z) (hc : 3≤card (into G A z)) (j : Fin n) :
    HasMate G S (without (without A j) i) i := by
  obtain ⟨u,hu,h₁,h₂⟩ := moreThanTwoRows hc j i
  exact ⟨u,⟨⟨hu.1,h₁⟩,h₂⟩,z,⟨hz,he⟩,hz,adjSym hu.2⟩

theorem allPartner (hp : 4≤card A) (hz : S z) (he : ∀ i,A i → adj G i z) :
    TwoPartners G A S := by
  have hs : inside A (into G A z) := fun _ h => ⟨h,adjSym (he _ h)⟩
  have := cardMono hs
  exact fun i hi j _ => mateBySize hz (he _ hi) (by omega) j

theorem NoPairCase.byOnePrefix (h : NoPairCase c F q b η)
    (hq : 2≤q) (hr : rep c G) (hp : pathOn G K P) (hl : P.length=2 ∨ P.length=4)
    (hy : P.getLast?=some y) (hi : A i) (he : adj G y i)
    (ha : 2*card A+P.length=2*b+4) (hS : apart A S)
    (hK : apart K (unionV A S)) (hs : card A+q≤card S)
    (hf : ∀ i,A i → 2≤card (into G S i))
    (hc : TwoPartners G A S) (hh : Roomy G A S (card A+q) (2*q)) : False := by
  obtain ⟨E,O,hp',he',ho,hE,hO,hb⟩ := splitParity F
  have h₀ := h.params
  have h₁ : 4≤E.sum := by
    obtain ⟨j,hj,hj'⟩ := h.mixed.2.2
    have hv := h.sizes _ hj
    have hi' := (List.mem_append.mp (hp'.mem_iff.mp hj)).resolve_right
      (fun h' => by have := ho _ h';omega)
    have ht := List.Perm.sum_nat (List.perm_cons_erase hi')
    rw [List.sum_cons] at ht;omega
  have h₂ : ∃ X m, Ramps G K X [E.sum] m ∧ inside X A ∧
      (∀ u,X u → u=i) ∧ card A=matchingBudget O+card X+m := by
    have h₃ := h.budget
    by_cases hv : P.length=E.sum
    · refine ⟨_,0,.done (Packs.single hp hv),fun _ h=>h.elim,fun _ h=>h.elim,?_⟩
      rw [emptyRowsCard];omega
    have hz : ¬emptyRows n i := fun h => h
    have hnone : Ramps G (emptyRows n) (emptyRows n) [] 0 :=
      .done ⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩
    have hR := Ramps.next (E.sum/2-P.length/2-1) hnone hp hy he hz (fun _ _ h => h)
    rw [show P.length+2*(E.sum/2-P.length/2-1+1)=E.sum by omega,
      show unionV K (emptyRows n)=K by funext x;apply propext;simp [unionV,emptyRows]] at hR
    refine ⟨_,_,hR,?_,?_,?_⟩
    · simp [inside,plusRoot,emptyRows,hi]
    · simp [plusRoot,emptyRows]
    rw [rootedCard hz,emptyRowsCard];omega
  obtain ⟨X,m,hm,hX,hx,hb'⟩ := h₂
  have ht : Launch G A S K X O [E.sum] m q := by
    refine ⟨hS,hK,hX,?_,hO.trans h.odds,h₀.1,hb',hs,hm⟩
    intro j hj
    have := h.sizes _ (hp'.mem_iff.mpr (List.mem_append_right _ hj))
    have := ho _ hj
    omega
  have hu := ht.byRows hq hf (by
    intro u hu
    obtain ⟨v,hv,hh⟩ := hc u hu i hi
    exact ⟨v,⟨⟨hv.1.1,fun h => hv.1.2 (hx v h)⟩,hv.2⟩,hh⟩) hh
  apply h.avoids
  refine rainbowContain (F:=E.sum::O) ?_
    (repCopy hr (permCopy (List.perm_append_comm (l₂:=[E.sum])) hu))
  let blocks := E::(O.map fun i => [i])
  have hb₁ : blocks.flatten=E++O := by simp only [blocks,List.flatten_cons,(singleBlocks O).1]
  have hb₂ : blocks.map List.sum=E.sum::O := by simp only [blocks,List.map_cons,(singleBlocks O).2]
  rw [←hb₂];apply cutGroups;rwa [hb₁]

end
end MixedForest
