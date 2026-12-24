import MixedForest.GuardedSeeds

/-! # A direct large-count packing test on both even flags -/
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


def seedRoom (B m ξ E : Nat) : Prop :=
  m<E ∧ (E-ξ)*(E-ξ)+2*m*B*B < 2*E*B*B+B*(E-ξ)

theorem seedRoom.enough {B : Nat} (he : seedRoom B m ξ E)
    (h : B*d≤E-ξ) : m+chooseTwo d<E := by
  by_cases hd : d=0
  · subst d;simpa [chooseTwo] using he.1
  have hx := he.2
  have ht : B≤E-ξ := by
    have := Nat.mul_le_mul_left B (show 1≤d by omega)
    rw [Nat.mul_one] at this;omega
  have hv := Nat.sub_add_cancel ht
  have hh : B*d-B≤E-ξ-B := Nat.sub_le_sub_right h _
  have hw := Nat.mul_le_mul h hh
  have hb := Nat.mul_le_mul_left B (show 1≤d by omega)
  rw [Nat.mul_one] at hb
  have := Nat.sub_add_cancel hb
  have hk := congrArg (B*B*·) (twiceChoose d)
  have h₀ : (E-ξ)*(E-ξ) + B*B*d ≥ (B*d)*(B*d)+B*(E-ξ) := by
    rw [Nat.mul_sub,Nat.mul_sub] at hw
    have := Nat.mul_le_mul_left (B*d) hb
    have := Nat.mul_le_mul_left (E-ξ) ht
    grind
  apply Nat.lt_of_mul_lt_mul_right (a:=B*B*2)
  grind

theorem strongAt (G : Graph n) (A : VSet n) (hη : η≤1)
    (hq : 2≤q) (hb : 2*q+1≤card A+η)
    (hl : holes G A (outside A)+ξ≤countIn G (outside A))
    (he : seedRoom (card A+η-1) (card (outside A)) ξ (countIn G (outside A)))
    (ht : holes G A (outside A)<q*(card (outside A)-4-ℓ+1)) :
    Starts G A (outside A) (earlyStrong G A ℓ) η := by
  obtain ⟨U,hu,hk,ho⟩ := firstLabels (A:=A)
    (fun i => card (outside A)-card (into G (outside A) i)) (show 2-η≤card A by omega)
  have h₁ (i) (hi : U i) :
      (card A+η-1)*(card (outside A)-card (into G (outside A) i)) ≤ holes G A (outside A) := by
    let T := plusRoot (diffV A U) i
    have hm : inside T A := by rintro _ (rfl|h); exact hu _ hi; exact h.1
    have hc : card T=card A+η-1 := by
      unfold T;rw [rootedCard (show ¬diffV A U i from fun h => h.2 hi)]
      have := cardSubtract hu;omega
    rw [←hc,Nat.mul_comm]
    refine holesFloor G (fun _ h h' => h' h) hm ?_
    rintro j (rfl|h)
    · have := cardMono (show inside (into G (outside A) j) (outside A) from fun _ h => h.1)
      omega
    have := ho i hi j h
    have := cardMono (show inside (into G (outside A) j) (outside A) from fun _ h => h.1)
    omega
  have h₂ : inside U (earlyStrong G A ℓ) := by
    intro i hi
    unfold earlyStrong
    apply Classical.byContradiction
    intro hh
    have hc := Nat.mul_le_mul_left q (Nat.le_of_not_lt hh)
    rw [← Nat.mul_assoc,Nat.mul_comm q 2] at hc
    exact Nat.not_le_of_gt ht (Nat.le_trans hc (Nat.le_trans
      (Nat.mul_le_mul_right _ (show 2*q≤card A+η-1 by omega)) (h₁ i hi)))
  apply principalStarts hη hu h₂ (by omega)
  intro i hi
  have hs := he.enough (Nat.le_trans (h₁ i hi)
    (show holes G A (outside A)≤countIn G (outside A)-ξ by omega))
  have heq := countTouches G (outside A) (fun y => adj G y i)
  have hc := countCap G (diffV (outside A) (fun y => adj G y i))
  rw [untouchedCard] at hc
  omega



def freeDepth (b q : Nat) := min (2*q) (b-q)

structure DemandGate (q b η m ξ E r : Nat) : Prop where
  space : 2*q+freeDepth b q≤m-4
  good : seedRoom (b+η-1) m ξ E
  first : E-ξ<q*(m-4-freeDepth b q+1)
  second : E-ξ<m-4+(2*q-2)*(r-4)
  paid : RowTest (E-ξ) (m-4) (b+q) (2*q) (r-4) (freeDepth b q)
  entry : 6≤r

theorem NoPairCase.expensiveAt (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hq : 2≤q) (hr : rep c G) (ha : card A=b)
    (hf : ∀ i,A i → r≤card (into G (outside A) i))
    (hξ : ξ=advance n q b η+2+η)
    (hg : DemandGate q b η (n-b) ξ (countIn G (outside A)) r) :
    False := by
  have hp := h.params
  have hM : card (outside A)=n-b := by have := cardOutside A;omega
  rw [←hM] at hg
  let m := card (outside A)-4
  let ℓ := freeDepth b q
  let t := min (r-4) ((m-ℓ+1)/2)
  have hs : q≤ℓ ∧ 2*q+ℓ≤m := by
    have := hg.space
    unfold ℓ freeDepth m at *;omega
  have hd : holes G A (outside A)≤countIn G (outside A)-ξ := by have := h.cuts hr ha;omega
  have hf' := hg.entry
  have ht : holes G A (outside A)<q*(m-ℓ+1) := Nat.lt_of_le_of_lt hd hg.first
  have hw := strongAt G A (η:=η) (ξ:=ξ) (by omega) hq (by omega)
    (by have := h.cuts hr ha;omega) (by rw [ha];exact hg.good) ht
  apply h.highStarts he hr ha hw (t:=r-4) (r:=t) hq rfl (by unfold t;omega)
    (by unfold t m at *;omega) (fun i hi => by have := hf i hi;omega) ht
  · change _<m+_
    by_cases h' : t=r-4
    · rw [h']
      exact Nat.lt_of_le_of_lt hd hg.second
    have hh : m≤2*t+ℓ := by unfold t at *;omega
    have := Nat.mul_le_mul_left q (show m-ℓ+1≤2*t+1 by omega)
    have := congrArg (·*t) (show 2*q-2+2=2*q by omega)
    by_cases h' : m=2*t+ℓ
    · grind
    have := Nat.mul_le_mul_left q (show m-ℓ+1≤2*t by omega)
    have : 2*t≤m := by unfold t;omega
    grind
  exact fun j h₁ h₂ h₃ => Nat.lt_of_le_of_lt hd (hg.paid j h₁ h₂ h₃)

end
end MixedForest
