import MixedForest.WidePrices

/-! # Fixed-cut packing above the bounded interval -/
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

theorem largeCost {y : Nat} (hq : 3≤q) (hq' : q≤6) (hm : 96≤m)
    (hy : y≤largeLimit q m) : y<q*(m-4-2*q+1) := by
  have h := bend (a:=24) (b:=40) (c:=710) (d:=0) (e:=384)
    (by decide) (by decide) hq hq'
  have ha := Nat.mul_le_mul_left (4*q-7) hm
  have hb := congrArg (·*m) (Nat.sub_add_cancel (show 7≤4*q by omega))
  have hs := Nat.mul_le_mul_right m (show 2*((q+1)/2)≤q+1 by omega)
  have hd : 8*((3*m+30)/8)≤3*m+30 := by omega
  have hr := congrArg (q*·) (show m-4-2*q+1+2*q+3=m by omega)
  unfold largeLimit at hy
  grind

theorem largeSafe (hb : 64≤b) (hq : q≤6) (he : η≤1)
    (hξ : 2+η≤ξ) (hu : m≤2*b) (hl : 3*b≤2*m) :
    Protection q b η m ξ (3*m/2) := by
  have ht : ∀ i,(b-2)*i≤3*m/2 → i≤3 := by
    intro i hi
    apply Nat.le_of_not_gt;intro hv
    have := Nat.mul_le_mul_left (b-2) (show 4≤i by omega)
    omega
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro i hi
    have hx := ht i hi
    have hh := chooseMonotone (show i≤3 by omega)
    have : chooseTwo 3=3 := by decide
    unfold residualNeed
    by_cases h : i=0
    · subst i
      rw [show chooseTwo 0=0 by decide]
      omega
    have := Nat.mul_le_mul_left (b-2) (show 1≤i by omega)
    omega
  · intro i hi
    unfold guardLoss at hi
    have hx := ht i (by omega)
    have hh := chooseMonotone hx
    have : chooseTwo 3=3 := by decide
    unfold residualNeed guardLoss; omega

theorem largeSeed {y : Nat} (hb : 64≤b) (hu : m≤2*b) (hξ : ξ≤y)
    (hy : y≤6*m) (hl : 3*m<2*y) :
    seedRoom (b+η-1) m ξ y := by
  have hh : 3*(y-ξ)<2*(b+η-1)*(b+η-1) := by
    have := Nat.mul_le_mul (show 63≤b+η-1 by omega) (show b-1≤b+η-1 by omega)
    grind
  have := Nat.mul_le_mul (show y-ξ≤6*m by omega) (show y-ξ≤6*m by omega)
  have hx : (y-ξ)*(3*(y-ξ))≤ y*(2*(b+η-1)*(b+η-1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_right ((b+η-1)*(b+η-1)) (show 3*m+1≤2*y by omega)
  have := Nat.mul_pos (show 0<b+η-1 by omega) (show 0<b+η-1 by omega)
  unfold seedRoom
  grind


theorem longLinkPrice (hb : 64≤b) (hq : q≤6) (hm : 3*b≤2*m)
    (hj : 2*q≤k) (hk : k≤b+q) :
    q*(m-4-2*q+1) ≤ requiredMisses (m-4) (b+q) (2*q) k := by
  let t := m-4+1-k
  let u := k-2*q
  have hv : t≥2*q := by unfold t;omega
  have hh : k=u+2*q := (Nat.sub_add_cancel hj).symm
  have hl : m-4-2*q+1=u+t := by unfold t u;omega
  have hs := Nat.mul_le_mul_right u hv
  have hx := Nat.mul_le_mul_right t (show k≤2*max ((k+1)/2) (k+2*q-(b+q)) by omega)
  rw [hh] at hx
  rw [hl]
  unfold requiredMisses
  change _ ≤ _*t
  grind

theorem largeCheck (hb : 64≤b) (hq : 2≤q) (hq' : q≤6)
    (he : η≤1) (hξ : 2+η≤ξ) (hu : m≤2*b) (hm : 3*b≤2*m) :
    Coupled q b η m ξ (q+1) ((3*m+30)/8) 0 (largeLimit q m) (3*m/2) := by
  have h₀ : 96≤m := by omega
  refine ⟨largeSafe hb hq' he hξ hu hm,?_⟩
  by_cases h : q=2
  · left;subst q;unfold largeLimit;omega
  have hq₀ : 3≤q := by omega
  have hl := largeCost hq₀ hq' h₀ (y:=largeLimit q m) (Nat.le_refl _)
  have ha : largeLimit q m≤6*m :=
    Nat.le_trans (Nat.le_of_lt hl) (Nat.mul_le_mul hq' (by omega))
  have hs : (q+1)*(2*q+3)+(3*m+30)/8 < ξ+3*m/2+1 := by
    have hh := Nat.mul_le_mul (show q+1≤7 by omega) (show 2*q+3≤15 by omega)
    omega
  have h₁ : ∀ y, 3*m/2+ξ<y →
      centerLine q m ξ (q+1) ((3*m+30)/8) 0 y := by
    intro y hy
    let γ := 4*(q+1)+(3*m+30)/8
    have hh : γ<m-4 := by unfold γ;omega
    have hr := Nat.mul_le_mul_left (y-γ) (show q+1≤2*q-2 by omega)
    have := Nat.mul_lt_mul_of_pos_left hh (show 0<q+1 by omega)
    have := congrArg (·*(q+1)) (Nat.sub_add_cancel (show γ≤y by omega))
    have := congrArg (·*(2*q-2)) (Nat.sub_add_cancel (show γ≤y by omega))
    have := Nat.mul_le_mul_right (q+1) (show y-ξ≤y by omega)
    unfold centerLine
    change _ + (2*q-2)*γ < _
    grind
  by_cases hx : largeLimit q m≤ξ+3*m/2
  · exact .inl hx
  have hf : freeDepth b q=2*q := by unfold freeDepth;omega
  right
  refine ⟨by omega,largeSeed hb hu (by omega) (by omega) (by omega),
    largeSeed hb hu (by omega) (by omega) (by omega),?_,by rw [hf];omega,
    h₁ _ (by omega),h₁ _ (by omega),?_⟩
  · have he' := Nat.mul_le_mul_left (q+1) (show 5≤2*q+3 by omega)
    rw [Nat.mul_comm 5];omega
  intro i hi hi'
  by_cases h₃ : 2*q≤i
  · have := longLinkPrice hb hq' hm h₃ hi'
    exact .inl (by omega)
  have he' := Nat.mul_le_mul_left (q+1) (show i+3≤2*q+3 by omega)
  exact .inr ⟨.inl (by omega),by omega⟩



namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem boundedHost (he : evenCount F≤2) (hq : 2≤q) (ht : q≤6) :
    b<64 := by
  apply Nat.lt_of_not_ge; intro hb
  have hη := h.params.2.2.1
  have hm := h.wide ht hb
  obtain ⟨h₁,h₂⟩ := h.wideEstimates ht hb
  exact h.coupled he hq h.lift.full h.cut.amount h.cut.low rfl
    h₁ (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) h₂)
    (largeCheck hb hq ht (by omega) (by omega) hm.2.2 hm.2.1)
end Scene

end
end MixedForest
