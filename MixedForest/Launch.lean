import MixedForest.RampLabels

/-! # Combining the occupied prefixes and the free chains -/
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

structure Launch (G : Graph n) (A S K B : VSet n) (F J : List Nat) (m q : Nat) : Prop where
  separate : apart A S
  reserve : apart K (unionV A S)
  heads : inside B A
  odds : ∀ i∈F, 5≤i ∧ i%2=1
  number : F.length=q
  positive : 1≤q
  budget : card A=matchingBudget F+card B+m
  size : card A+q≤card S
  fixed : Ramps G K B J m

theorem partnerDemand (ha : apart A S) (hx : A x)
    (h₀ : card B+2≤card A) (hd : 2≤card (into G S x))
    (hp : holes G A S<card S+2*(card A-card B-2)) :
    HasMate G S (without (diffV A B) x) x := by
  apply Classical.byContradiction;intro h
  let X := without (diffV A B) x
  let Y := into G S x
  have hi : inside X (without A x) := fun i hi => ⟨hi.1.1,hi.2⟩
  have hu : inside Y S := fun _ hy => hy.1
  have he : noCross G X Y := fun i y hi hy he => h ⟨i,hi,y,hy,hy.1,he⟩
  have hl := holesMono G (show apart (without A x) S from fun _ hh => ha _ hh.1) hi hu
  have hm := holesTotal G (show apart X Y from fun i hx hy => ha _ hx.1.1 hy.1)
  rw [he.zero,Nat.add_zero] at hm
  rw [hm] at hl
  have ht := holesStep G ha hx
  have hv := cardAfter A B
  have hz := cardMinAfter (diffV A B) x
  change card (diffV A B)≤card X+1 at hz
  change 2≤card Y at hd
  change holes G A S+card Y=_ at ht
  have h₁ := Nat.mul_le_mul_right (card Y) (show card A-card B-2+1≤card X by omega)
  have h₂ := Nat.mul_le_mul_left (card A-card B-2) hd
  rw [Nat.add_mul,Nat.one_mul] at h₁
  rw [Nat.mul_comm 2] at hp
  omega

namespace Launch
variable (h : Launch G A S K B F J m q)
include h

theorem floor : 2*q+card B+m≤card A ∧ q+card B≤card S ∧ 0<n := by
  have := h.size;have := h.number;have := h.positive;have := h.budget
  have := doubleOddBudget h.odds;have := cardOutside A
  omega

theorem combine (hx : inside X (diffV A B)) (hm : card X=m)
    (hu : apart X U) (hw : Armed G B U W X)
    (hw' : inside W S) (hv : inside V S) (hd : apart W V)
    (hodd : ∀ Z,apart Z A → q≤card Z →
      Planned G A S U V (unionV Z (diffV (diffV A B) X)) (emptyRows n)
        F (matchingBudget F+q) (2*q))
    (ht : ∀ i,A i → t≤card (into G S i))
    (he : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → ℓ≤card (shared G S i j))
    (price : RowTest (holes G A S) (card S) (card A+q) (2*q) t ℓ) :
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
  exact hh.conclude ha (fun i h => h.elim (hv i) (hw' i)) h.floor.2.2 ht he price

end Launch


theorem ordinaryFree (ha : apart A S)
    (ho : ∀ i∈F,5≤i ∧ i%2=1)
    (hi : inside X A) (hl : card X=matchingBudget F)
    (hz : apart Z A) (hZ : F.length≤card Z) (hu : NearFirst G U W X) :
    Planned G A S U W (unionV Z X) (emptyRows n)
      F (matchingBudget F+F.length) (2*F.length) := by
  obtain ⟨P,hP,hX,hW,h₁⟩ := hu.order
  subst X
  exact oddFree ha ho hP hi (by rwa [cardList hP] at hl) hz hZ hW h₁

theorem Launch.low (h : Launch G A S K B F J m q)
    (hf : ∀ i,A i → 2≤card (into G S i))
    (hc : holes G A S<card S+2*(card A-card B-2))
    (hd : holes G A S+7≤2*card S) (hs : card A+q+3≤card S) :
    copyIn G (F++J) := by
  have hl := h.floor
  have hq := h.positive
  have hN := h.number
  have hh := h.budget
  have ha := h.separate
  have hb := cardSubtract h.heads
  obtain ⟨x,hx,hgood⟩ := commonCenter ha (by omega : holes G A S+4≤2*card S) (by omega)
  have hp := partnerDemand (B:=B) ha hx (by omega) (hf x hx) hc
  let U : VSet n := fun i => i=x
  have ht : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → 2≤card (shared G S i j) := hgood
  have price : RowTest (holes G A S) (card S) (card A+q) (2*q) 2 2 := by
    intro j hj hj' he
    have := twinSlotPrice (m:=card S) (k:=j) (by omega) (by omega)
    have := Nat.mul_le_mul_right (card S+1-j) (Nat.le_max_left ((j+1)/2) (j+2*q-(card A+q)))
    unfold requiredMisses;omega
  by_cases he : B x
  · have hg : Armed G B U S (diffV A B) :=
      ⟨fun i j _ _ hi hj => Eq.trans hi (Eq.symm hj),by
        intro i _ hi _;change i=x at hi;subst i
        exact hp.more (fun _ h => h.1)⟩
    obtain ⟨X,hi,hX,hw⟩ := splitMate hg (show m≤card (diffV A B) by omega)
    refine h.combine (V:=emptyRows n) hi hX ?_ hw (fun _ h => h)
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
  refine h.combine hi hm (fun _ h => (hX _ h).1.2) hw (fun _ h => False.elim h)
    (fun _ h => h) (fun _ h => False.elim h) ?_ hf ht price
  intro Z hz hzz
  have h₀ := cardSubtract hi
  rw [←hN]
  apply ordinaryFree ha h.odds (fun _ h => h.1.1) (by omega) hz (by omega)
  refine ⟨fun _ _ _ _ he he' => Eq.trans he (Eq.symm he'),?_⟩
  intro i _ hi' _
  change i=x at hi';subst i
  exact ⟨y,⟨⟨hy.1,fun h => (hX y h).2 rfl⟩,hy.2⟩,r,hr⟩

end
end MixedForest
