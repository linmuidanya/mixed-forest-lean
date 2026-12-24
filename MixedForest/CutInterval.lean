import MixedForest.SmallLarge

/-! # The two endpoints and the demand-by-demand test for an entire exterior interval -/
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

variable {lo hi γ θ : Nat}

theorem seedRoom.mid {a : Nat} (hl : seedRoom a m ξ lo) (hu : seedRoom a m ξ hi)
    (h₀ : ξ≤lo) (h₁ : lo≤E) (h₂ : E≤hi) : seedRoom a m ξ E := by
  have he (y) (hy : ξ≤y) :
      (y-ξ)*(y-ξ)+2*m*a*a<2*y*a*a+a*(y-ξ) ↔
      1*(y-ξ)*(y-ξ)+0*(y-ξ)+2*m*a*a<2*ξ*a*a+(2*a*a+a)*(y-ξ) := by
    have := congrArg (fun t => 2*t*a*a) (Nat.sub_add_cancel hy)
    grind
  exact ⟨Nat.lt_of_lt_of_le hl.1 h₁,(he E (by omega)).mpr
    (bend ((he _ h₀).mp hl.2) ((he hi (by omega)).mp hu.2) (by omega) (by omega))⟩

def centerLine (q m ξ ℓ γ θ y : Nat) : Prop :=
  (y-ξ)*ℓ + (2*q-2)*(4*ℓ+γ) < (m-4)*ℓ + (2*q-2)*(y+θ)

theorem centerLine.mid (hl : centerLine q m ξ ℓ γ θ lo)
    (hu : centerLine q m ξ ℓ γ θ hi)
    (h₀ : ξ≤lo) (h₁ : lo≤E) (h₂ : E≤hi) : centerLine q m ξ ℓ γ θ E := by
  unfold centerLine at *
  by_cases ht : ℓ≤2*q-2
  · have := Nat.mul_le_mul_right (E-lo) ht
    have := congrArg (·*ℓ) (show E-ξ=lo-ξ+(E-lo) by omega)
    have := congrArg ((2*q-2)*·) (show E+θ=lo+θ+(E-lo) by omega)
    grind
  have := Nat.mul_le_mul_right (hi-E) (show 2*q-2≤ℓ by omega)
  have := congrArg (·*ℓ) (show hi-ξ=E-ξ+(hi-E) by omega)
  have := congrArg ((2*q-2)*·) (show hi+θ=E+θ+(hi-E) by omega)
  grind

def rowPass (q b m ξ ℓ γ θ lo hi j : Nat) : Prop :=
  hi < ξ+requiredMisses (m-4) (b+q) (2*q) j ∨
  ((j≤freeDepth b q ∨ b+q<j+2*q) ∧
    ℓ*(j+3)+γ < θ+max lo (ξ+requiredMisses (m-4) (b+q) (2*q) j))

structure Segment (q b η m ξ ℓ γ θ lo hi : Nat) : Prop where
  scale : 2*q+freeDepth b q≤m-4
  seed₁ : seedRoom (b+η-1) m ξ lo
  seed₂ : seedRoom (b+η-1) m ξ hi
  degree : 5*ℓ+γ<lo+θ
  cap : hi<ξ+q*(m-4-freeDepth b q+1)
  link₁ : centerLine q m ξ ℓ γ θ lo
  link₂ : centerLine q m ξ ℓ γ θ hi
  rows : ∀ j,1≤j → j≤b+q → rowPass q b m ξ ℓ γ θ lo hi j

theorem Segment.active (z : Segment q b η m ξ ℓ γ θ lo hi)
    (h₀ : ξ≤lo) (h₁ : lo≤E) (h₂ : E≤hi) (he : E+θ≤ℓ*r+γ) :
    DemandGate q b η m ξ E r := by
  have hr : 6≤r := by
    have := z.degree
    apply Nat.le_of_not_gt;intro h
    have := Nat.mul_le_mul_left ℓ (show r≤5 by omega)
    rw [Nat.mul_comm ℓ 5] at this;omega
  refine ⟨z.scale,z.seed₁.mid z.seed₂ h₀ h₁ h₂,by have := z.cap;omega,?_,?_,hr⟩
  · have hv := z.link₁.mid z.link₂ h₀ h₁ h₂
    unfold centerLine at hv
    have := Nat.mul_le_mul_left (2*q-2) he
    have := congrArg (fun t => (2*q-2)*t*ℓ) (show r-4+4=r by omega)
    apply Nat.lt_of_mul_lt_mul_right (a:=ℓ)
    grind
  intro j hj hk h
  have hp := z.rows _ hj hk
  rcases hp with hp|⟨hu,hp⟩
  · omega
  have hh := Nat.mul_le_mul_left ℓ (show r≤j+3 by omega)
  omega

structure Coupled (q b η m ξ ℓ γ θ hi D : Nat) : Prop where
  first : Protection q b η m ξ D
  later : hi≤ξ+D ∨ Segment q b η m ξ ℓ γ θ (ξ+D+1) hi

theorem NoPairCase.coupled (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hq : 2≤q) (hr : rep c G) (ha : card A=b)
    (hf : ∀ i,A i → r≤card (into G (outside A) i))
    (hξ : ξ=advance n q b η+2+η)
    (hs : countIn G (outside A)≤hi) (ht : countIn G (outside A)+θ≤ℓ*r+γ)
    (hg : Coupled q b η (n-b) ξ ℓ γ θ hi D) : False := by
  by_cases h₀ : countIn G (outside A)≤D+ξ
  · exact h.protected hq he hr ha (hξ ▸ hg.first) (by omega)
  have hd := hg.later.resolve_left (by omega)
  exact h.expensiveAt he hq hr ha hf hξ (hd.active (by omega) (by omega) hs ht)

end
end MixedForest
