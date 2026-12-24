import MixedForest.MatchBarrier

/-! # The terminal and stub graph on real rows -/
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


def roster (A : VSet n) := (List.finRange n).filter fun v => decide (A v)

@[simp] theorem inRoster : i∈roster A ↔ A i := by simp [roster]

theorem rosterNd (A : VSet n) : (roster A).Nodup := (List.nodup_finRange n).filter _

theorem rosterLen (A : VSet n) : (roster A).length=card A := rfl

/-- Use one index per stub, even if two of them have the same hub label. -/
inductive Pin (n : Nat) where
  | tip (i : Fin n)
  | arm (i : Fin n)
  | left (i : Fin n)
  | right (i : Fin n)
deriving DecidableEq

open Pin

variable {V O D₀ J₀ : VSet n}
variable {R₀ : Pin n → Pin n → Prop} {Dₛ Zₛ : List (Pin n)}

def board (U T A B : VSet n) : List (Pin n) :=
  (roster U).map tip ++ (roster T).map arm ++ (roster A).map left ++ (roster B).map right

theorem boardLen (U T A B : VSet n) :
    (board U T A B).length=card U+card T+card A+card B := by simp [board,rosterLen,Nat.add_assoc]

theorem boardNd (U T A B : VSet n) : (board U T A B).Nodup := by
  have h : ∀ (S : VSet n) (p : Fin n → Pin n), (∀ i j,p i=p j → i=j) →
      ((roster S).map p).Nodup := fun S p ht => mappedDistinct (rosterNd _) (fun i _ j _ => ht i j)
  have h₁ := h U tip (by simp)
  have h₂ := h T arm (by simp)
  have h₃ := h A left (by simp)
  have h₄ := h B right (by simp)
  simp [board,List.nodup_append,h₁,h₂,h₃,h₄]
  grind

@[simp] theorem inTip : tip i∈board U T A B ↔ U i := by simp [board]
@[simp] theorem inArm : arm i∈board U T A B ↔ T i := by simp [board]
@[simp] theorem inLeft : left i∈board U T A B ↔ A i := by simp [board]
@[simp] theorem inRight : right i∈board U T A B ↔ B i := by simp [board]

def port (G : Graph n) (f : Fin n → Fin n) : Pin n → Pin n → Prop
  | .tip i, .left j | .tip i, .right j | .left j, .tip i | .right j, .tip i => adj G i j
  | .arm i, .right j | .right j, .arm i => adj G (f i) j
  | .left i, .right j | .right i, .left j => i=j
  | _, _ => False

theorem portSym (a b : Pin n) : port G f a b → port G f b a := by
  cases a <;> cases b <;> simp [port] <;> grind

theorem separateReps (U : VSet n) (H : Fin n → Fin n → Prop)
    (hs : ∀ i j,H i j → H j i) (hr : ∀ i,U i → H i i) :
    ∃ A, inside A U ∧ (∀ i j,A i → A j → H i j → i=j) ∧
      (∀ i,U i → ∃ j,A j ∧ H i j) := by
  let good (k : Nat) := ∃ A, inside A U ∧ (∀ i j,A i → A j → H i j → i=j) ∧ card A=k
  obtain ⟨k,⟨A,ha,hb,hc⟩,hm⟩ := attain good (card U)
    ⟨_,(fun _ => False),fun _ h => False.elim h,fun _ _ h => False.elim h,rfl⟩
    (fun _ ⟨_,h,_,hj⟩ => hj ▸ cardMono h)
  refine ⟨A,ha,hb,?_⟩
  intro i hi
  apply Classical.byContradiction;intro hn
  have he : ¬A i := fun h => hn ⟨i,h,hr i hi⟩
  have h := hm _ ⟨plusRoot A i,by unfold inside plusRoot at *;grind,by unfold plusRoot;grind,rfl⟩
  rw [rootedCard he] at h;omega

end
end MixedForest
