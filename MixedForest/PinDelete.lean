import MixedForest.Board

/-! # Counting the deleted half-rows, with intact rows matched internally -/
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


variable {V O D₀ J₀ : VSet n}
variable {R₀ : Pin n → Pin n → Prop} {Dₛ Zₛ : List (Pin n)}

open Pin

def living (U : VSet n) (D : List (Pin n)) : VSet n := fun x => U x ∧ tip x∉D
def sunk (S : VSet n) (D : List (Pin n)) : VSet n := fun i => S i ∧ left i∈D ∧ right i∈D
def halfRow (S : VSet n) (D : List (Pin n)) : VSet n := fun i => S i ∧
  ((left i∈D ∧ right i∉D) ∨ (left i∉D ∧ right i∈D))
def activeHalf (G : Graph n) (S W : VSet n) (D : List (Pin n)) : VSet n :=
  fun i => halfRow S D i ∧ ∃ x,W x ∧ adj G x i
def intact (S : VSet n) (D : List (Pin n)) : VSet n := fun i => S i ∧ left i∉D ∧ right i∉D
def spareHalf (D : List (Pin n)) (i : Fin n) : Pin n := if left i∈D then right i else left i

theorem boardPay (U S : VSet n) (Dₛ : List (Pin n)) :
    card U + 2*card (sunk S Dₛ)+card (halfRow S Dₛ) ≤ Dₛ.length+card (living U Dₛ) := by
  let X : VSet n := fun i => S i ∧ left i∈Dₛ
  let Y : VSet n := fun i => S i ∧ right i∈Dₛ
  let L := sunk S Dₛ
  have hv := cardSubtract (show inside (living U Dₛ) U from fun _ h => h.1)
  have hx := cardSubtract (show inside L X from fun i h => ⟨h.1,h.2.1⟩)
  have hy := cardSubtract (show inside L Y from fun i h => ⟨h.1,h.2.2⟩)
  have hb : card (halfRow S Dₛ)=card (diffV X L)+card (diffV Y L) := by
    apply partCardSplit <;> simp only [apart,diffV,X,Y,L,sunk,halfRow] <;> grind
  have hm := lenSubset (r:=Dₛ) (boardNd (diffV U (living U Dₛ)) (fun _ => False) X Y)
    (by intro x h;cases x <;> simp [diffV,living,X,Y] at h <;> grind)
  rw [boardLen] at hm
  unfold L at *
  omega

theorem intactPairs (G : Graph n) (f : Fin n → Fin n) (A : List (Fin n)) :
    Matched (port G f) (A.map left ++ A.map right) := by
  induction A with
  | nil => exact matchNil _
  | cons i A ih =>
    have ht : port G f (left i) (right i) := by simp [port]
    exact (ih.push ht).perm ((List.perm_append_comm.trans (List.perm_append_comm.cons (right i))).symm.cons _)

theorem rowBoardNd (S : VSet n) : ((roster S).map left++(roster S).map right).Nodup := by
  have h := boardNd (fun _ => False) (fun _ => False) S S
  simp only [board,List.append_assoc] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.1

def isolatedStub (T W : VSet n) (D : List (Pin n)) (H : Pin n → Pin n → Prop) : VSet n :=
  fun i => T i ∧ arm i∉D ∧ ∀ x,W x → ¬H (arm i) (tip x)

structure PinCut (G : Graph n) (f : Fin n → Fin n) (U T S A : VSet n)
    (Dₛ : List (Pin n)) (R₀ : Pin n → Pin n → Prop) : Prop where
  barrier : MatchBarrier (port G f) (board U T S S) Dₛ R₀
  repIn : inside A (living U Dₛ)
  distinct : ∀ i j,A i → A j → R₀ (tip i) (tip j) → i=j
  represented : ∀ i,living U Dₛ i → ∃ j,A j ∧ R₀ (tip i) (tip j)

theorem pinCut (he : (card U+card T)%2=0) (hf : ¬Matched (port G f) (board U T S S)) :
    ∃ A Dₛ R₀, PinCut G f U T S A Dₛ R₀ := by
  obtain ⟨Dₛ,R₀,hb⟩ := matchBarrier (boardNd ..) (by rw [boardLen];omega) portSym hf
  obtain ⟨A,ha,hd,hr⟩ := separateReps (living U Dₛ) (fun i j => R₀ (tip i) (tip j))
    (fun i j => hb.sym _ _) (fun i hi => hb.refl _ (inTip.mpr hi.1))
  exact ⟨_,_,_,hb,ha,hd,hr⟩

end
end MixedForest
