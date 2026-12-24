import MixedForest.Contour

/-! # The host price with an integral clique surplus -/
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

def additional (c : Coloring n) (b q : Nat) :=
  UsesColors c-(chooseTwo (2*b+q+2)+2)

def plusWidth (q b d : Nat) := 2*b+5*q+9+4*d

theorem rimHigh (hq : 7≤q) (hb : 2*q≤b) (hη : η=1 ∨ η=0 ∧ 2*q+2≤b) :
    2*rimWidth q b η ≤ b*(2*b+5*q+9) := by
  have := widthFormula (b:=b) (by omega : 1≤q) (show η≤1 by omega)
  rcases hη with h|⟨h,hb'⟩
  · have := Nat.mul_le_mul_right (q+3) hb;grind
  have := Nat.mul_le_mul_left (q+3) hb';grind

namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀

theorem actual :
    2*away R C+d = d*(2*C.length+d)+2*missing G (verts C)+4+2*additional c b q := by
  have he : UsesColors c=chooseTwo (2*b+q+2)+2+additional c b q := by
    have := a₀.palette;unfold additional;omega
  have hc := a₀.lengths
  have hh := a₀.price.1
  have hl := missingEq G (verts C)
  rw [hc.2.2.1] at hl
  have := twiceChoose C.length
  have hw := twiceChoose (2*b+q+2)
  rw [←hc.2.2.2.2.1] at hw he
  grind

theorem over :
    2*b*(n-C.length) ≤ rimWidth q b η+2*b*d+2*additional c b q := by
  obtain ⟨hq,hb,hη,hN,hn⟩ := a₀.params
  have he : UsesColors c=chooseTwo (2*b+q+2)+2+additional c b q := by
    have := a₀.palette;unfold additional;omega
  have hl := a₀.palette.2.1
  have hs := splitExact (show b≤n by omega)
  have hw := widthFormula (b:=b) hq (by omega : η≤1)
  have := twiceChoose (b+1)
  have := twiceChoose (2*b+q+2)
  have h := a₀.lengths
  have := congrArg (b*·) (show n-C.length+(2*b+q+2)=n+d by omega)
  grind

theorem scaled (hq : 7≤q) (hk : k≤4*b)
    (hp : 4*away R C≤k*(n-C.length)) :
    8*d*(2*C.length+d)+16*missing G (verts C)+32 ≤ 8*d+k*plusWidth q b d := by
  have hb := a₀.params.2.1
  have he := a₀.params.2.2.1
  have ht := rimHigh hq hb he
  have hW : 4*b*(n-C.length) ≤ b*plusWidth q b d+4*additional c b q := by
    have := a₀.over;unfold plusWidth;grind
  have hv : 16*away R C ≤ k*plusWidth q b d+16*additional c b q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
    have := Nat.mul_le_mul_left k hW
    have := Nat.mul_le_mul_left b hp
    have := Nat.mul_le_mul_right (additional c b q) hk
    grind
  have := a₀.actual
  grind
end Contour

end
end MixedForest
