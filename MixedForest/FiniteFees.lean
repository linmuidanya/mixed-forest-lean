import MixedForest.StripRays

/-! # A kernel-reducible cap for the bounded interval -/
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

variable {α β γ P₁ limit unit shift i₁ i₂ a₁ a₂ m₁ m₂ r₁ r₂ : Nat}

variable {fee loss slice width alloc j₀ margin W₀ center added : Nat}

instance {q b η M k j : Nat} : Decidable (otherCap q b η M k j) := by
  unfold otherCap;infer_instance

/-- A scan is evaluated by kernel reduction on the bounded inputs. -/
def eachBelow (k : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _=>Bool) true (fun i v => f i && v) k

theorem eachBelow.atIndex {f : Nat → Bool} (hh : eachBelow k f=true) (hi : m<k) :
    f m=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (f k && eachBelow k f)=true at hh
    rw [Bool.and_eq_true] at hh
    by_cases hk : m=k
    · exact hk.symm ▸ hh.1
    exact ih hh.2 (by omega)

def capAt (den M k j u : Nat) := k*M+den*u-k*den*(j+3)

def primary (q b η : Nat) :=
  capAt (2*b) (crossRows q b η) q (min (2*q) (b-q)) 1

def minFees (q b η : Nat) (n : Nat) : Nat :=
  Nat.rec (motive:=fun _=>Nat) (primary q b η) (fun i old =>
    let j := 2*q+i
    let k := slotPrice j (b-q)
    let M := crossRows q b η
    if otherCap q b η M k j then old else min old (capAt (2*b) M k j (1+η))) n

def feeAt (q b η : Nat) :=
  if b<3*q then minFees q b η (b-q+1) else primary q b η

theorem minFees.step (q b η i : Nat) :
    minFees q b η (i+1)=
      if otherCap q b η (crossRows q b η) (slotPrice (2*q+i) (b-q)) (2*q+i)
        then minFees q b η i else min (minFees q b η i)
          (capAt (2*b) (crossRows q b η) (slotPrice (2*q+i) (b-q)) (2*q+i) (1+η)) := rfl

theorem minFees.monotone (q b η : Nat) (h : k≤m) : minFees q b η m≤minFees q b η k := by
  induction m with
  | zero => rw [show k=0 by omega];omega
  | succ m ih =>
    by_cases he : k=m+1
    · rw [he];omega
    have := ih (by omega)
    rw [minFees.step]
    split <;> omega

theorem minFees.localBound (h : i₁<m) :
    minFees q b η m ≤
      capAt (2*b) (crossRows q b η) (slotPrice (2*q+i₁) (b-q)) (2*q+i₁) (1+η) ∨
    otherCap q b η (crossRows q b η) (slotPrice (2*q+i₁) (b-q)) (2*q+i₁) := by
  have hl := minFees.monotone q b η (show i₁+1≤m by omega)
  rw [minFees.step] at hl
  split at hl
  · exact Or.inr (by assumption)
  exact Or.inl (Nat.le_trans hl (Nat.min_le_right _ _))

theorem priceOfCap {M u₀ : Nat} (h : fee≤capAt d M k j₀ u₀)
    (hs : d*(j₀+3)≤M) : firstCap d M fee k j₀ u₀ := by
  have hh := Nat.mul_le_mul_left k hs
  unfold capAt at h
  rw [Nat.mul_assoc] at h
  unfold firstCap;rw [Nat.mul_assoc]
  omega

theorem admitAt (hq : 7≤q) (hb : 2*q≤b) (he : η≤1) (ha : fee≤feeAt q b η) :
    admits q b η fee := by
  constructor
  · apply priceOfCap _ (slotSpace hq he hb (by omega))
    unfold feeAt at ha
    split at ha
    · exact Nat.le_trans ha (minFees.monotone q b η (Nat.zero_le _))
    exact ha
  intro j hj hl hu
  rw [feeAt,ite_eq_left (by omega : b<3*q)] at ha
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  rcases minFees.localBound (q:=q) (b:=b) (η:=η) (m:=b-q+1) (i₁:=i) (by omega) with hh|hh
  · exact Or.inl (priceOfCap (Nat.le_trans ha hh) (slotSpace hq he hb hu))
  exact Or.inr hh

end
end MixedForest
