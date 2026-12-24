import MixedForest.PaidOmissions

/-! # Integer normalization of all comparisons at the crossover -/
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

/-- Real number of rows at the crossover, multiplied by 2b. -/
def crossRows (q b η : Nat) := 2*b*(b+q+2)+rimWidth q b η

/-- Extra rows above the intersection, in the same units. -/
def above (n q b η : Nat) := 2*b*(n-b)-crossRows q b η

def scaledCost (n q b η E : Nat) := 2*b*E-q*above n q b η

def roundFee (den M k b : Nat) :=
  min ((b-k)*(M%den)) (k*((den-M%den)%den))

def firstCap (den M fee k j u : Nat) :=
  fee+k*den*(j+3) ≤ k*M+den*u

def otherCap (q b η M k j : Nat) :=
  2*b*(4*q+2+3*k)*(j+3) <
    3*(k*M+roundFee (2*b) M k b+2*b*(2+η))

def admits (q b η fee : Nat) : Prop :=
  let M := crossRows q b η
  firstCap (2*b) M fee q (min (2*q) (b-q)) 1 ∧
  ∀ j, b-q<2*q → 2*q≤j → j≤b+q →
    firstCap (2*b) M fee (slotPrice j (b-q)) j (1+η) ∨
      otherCap q b η M (slotPrice j (b-q)) j

theorem crossRowsExact (hq : 1≤q) (he : η≤1) :
    crossRows q b η+2*η=3*b*b+(4*q+7)*b+(q+2)*(q+1) := by
  have := widthFormula (b:=b) hq he
  unfold crossRows;grind

theorem feeBound {M : Nat} (h : 0<width) (hb : k≤b) :
    roundFee width M k b+k*M ≤ k*(width*m)+b*(M-width*m) := by
  unfold roundFee
  by_cases hh : width*m≤M
  · have hl := Nat.mod_add_div M width
    have hv : m≤M/width := (Nat.le_div_iff_mul_le h).mpr (by rwa [Nat.mul_comm])
    have hi : M%width≤M-width*m := by
      have := Nat.mul_le_mul_left width hv;omega
    have := Nat.mul_le_mul_left (b-k) hi
    have := congrArg (·*(M-width*m)) (Nat.sub_add_cancel hb)
    have := congrArg (k*·) (Nat.sub_add_cancel hh)
    grind
  have hl := Nat.mod_add_div M width
  have hv : M/width<m := (Nat.div_lt_iff_lt_mul h).mpr (by rw [Nat.mul_comm];omega)
  have hi : (width-M%width)%width+M≤width*m := by
    have := Nat.mul_le_mul_left width hv
    have := Nat.mod_lt M h
    have := Nat.mod_le (width-M%width) width
    rw [Nat.mul_succ] at *
    omega
  have := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add] at this
  omega


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem ceilingRoom : above n q b η ≤ 2*b := by
  have hc := h.cycle;have hs := h.fits;have hd:=h.span
  have := h.ceiling
  have := congrArg (2*b*·) (show n-b+d=(n-ℓ)+(b+q+2) by omega)
  unfold above crossRows
  rw [Nat.mul_add,Nat.mul_add] at this
  omega

theorem realRow :
    crossRows q b η+above n q b η=2*b*(n-b)+2*advance n q b η := by
  have hq:=h.many;have hb:=h.long;have hη:=h.parity
  have := crossRowsExact (q:=q) (b:=b) (η:=η) (by omega) (by omega)
  have := splitExact (b:=b) (by have:=h.fits;omega : b≤n)
  have := twiceChoose (b+1)
  have := twiceChoose (2*b+q+2)
  have := congrArg (2*b*·) (Nat.sub_add_cancel (by have:=h.fits;omega : b≤n))
  unfold advance above
  grind

theorem realCost :
    scaledCost n q b η E+q*above n q b η=2*b*E := by
  apply Nat.sub_add_cancel
  have := Nat.mul_le_mul_left q h.ceilingRoom
  have := Nat.mul_le_mul_left (2*b) (show q≤E by have:=h.base;omega)
  grind

theorem nextPrice {u₀ : Nat} (hj : j₀≤b+q) (hl : q≤k)
    (hc : firstCap (2*b) (crossRows q b η) (scaledCost n q b η E) k j₀ u₀) :
    b*E ≤ b*(k*(n-b-4-j₀+1)+u₀)+k*advance n q b η := by
  have := h.realCost
  have := congrArg (k*·) h.realRow
  have := Nat.mul_le_mul_right (above n q b η) hl
  have := congrArg (k*(2*b)*·)
    (show n-b=n-b-4-j₀+1+(j₀+3) by have:=h.fits;omega)
  unfold firstCap at hc;grind

theorem outsidePrice (hj : j₀≤b+q) (hb : k≤b)
    (hc : otherCap q b η (crossRows q b η) k j₀) :
    (4*q+2)*(j₀+3)<3*(k*(n-b-4-j₀+1)+advance n q b η+2+η) := by
  have hh := h.realRow
  have he := h.many;have := h.long
  have hr := feeBound (M:=crossRows q b η) (m:=n-b)
    (by omega : 0<2*b) hb
  have hx : crossRows q b η-2*b*(n-b)≤2*advance n q b η := by omega
  have := Nat.mul_le_mul_left b hx
  have := congrArg (k*(2*b)*·)
    (show n-b=n-b-4-j₀+1+(j₀+3) by have:=h.fits;omega)
  unfold otherCap at hc
  apply Nat.lt_of_mul_lt_mul_left (a:=2*b)
  grind

theorem restrict (hd : 3*E≤(4*q+2)*r) :
    ¬admits q b η (scaledCost n q b η E) := by
  rintro ⟨hf,ht⟩
  have hb:=h.long
  apply h.obstruction
  refine ⟨hd,h.nextPrice (by omega) (Nat.le_refl _) hf,?_⟩
  intro j hj hl hu
  rcases ht j hj hl hu with hi|hi
  · exact Or.inl (by simpa only [Nat.add_assoc] using h.nextPrice hu (by unfold slotPrice;omega) hi)
  exact Or.inr (h.outsidePrice hu (by unfold slotPrice;omega) hi)

end Strip

end
end MixedForest
