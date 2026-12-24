import MixedForest.OffsetBill

/-! # Few odd paths and a large matching budget -/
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

def leftHost (q b : Nat) := (5*(2*b+q+4)-(if q%2=0 then 6 else 9))/4+1

theorem NoPairCase.afterLeft (h : NoPairCase c F q b η) : leftHost q b≤n := by
  have hl := h.params
  have hi : 2∉F := fun hh => by have := h.sizes _ hh;omega
  have hh : 5*F.sum<4*n+initialPrice F := by
    apply Nat.lt_of_not_ge;intro hx
    have hv := h.colors
    rw [←initialClassification h.mixed h.fits hx] at hv
    exact Nat.not_lt.mpr (arWitness h.avoids) hv
  simp only [initialPrice,hi,ite_false] at hh
  unfold leftHost
  split at hh <;> split <;> omega


namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀


theorem wide (hq : q≤6) (hb : 64≤b) :
    n-C.length≤b-1 ∧ 3*b≤2*(n-b) ∧ n-b≤2*b := by
  obtain ⟨hq',_,hη,hF,hn⟩ := a₀.params
  have hi := a₀.afterLeft
  unfold leftHost at hi
  have hl := a₀.lengths
  have hu := a₀.roundUp
  have hr := widthFormula (b:=b) hq' (show η≤1 by omega)
  have hh : (q+2)*(q+1)≤8*7 := Nat.mul_le_mul (by omega) (by omega)
  have hm := Nat.mul_le_mul_right b (show 2*q+3≤15 by omega)
  have hd := Nat.mul_le_mul_left (2*b) (show d≤6 by omega)
  have hw : 2*(n-C.length)≤b+30 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
    grind
  split at hi <;> omega

theorem wideActive (hq : q≤6) (hb : 64≤b)
    (he : EndsCharge G (verts C) A I B p) : C.length+1<4*p := by
  obtain ⟨hw,_⟩ := a₀.wide hq hb
  have hi := a₀.volume
  have ho := a₀.actual
  have hl := a₀.lengths
  have hr := Nat.mul_le_mul_left (2*p) (show n-C.length≤b-1 by omega)
  have h₁ := Nat.mul_le_mul_left (d+1) (show n-C.length-(if 0<p then 1 else 0)≤b by omega)
  have h₂ := Nat.mul_le_mul_left d (show 4*b+d≤2*C.length+d by omega)
  have h₃ := Nat.mul_le_mul_right b (show 1≤d by omega)
  apply Nat.lt_of_not_ge
  intro ht
  by_cases hp : 2≤p
  · have ha := he.lowChord hp (by omega)
    rw [hl.2.2.1] at ha
    have hv := Nat.mul_le_mul_left (2*p) (show b-1+1≤b by omega)
    have hd := Nat.mul_le_mul_left p (show 2*b≤C.length by omega)
    grind
  have h₄ := Nat.mul_le_mul_right (b-1) (show 2*p≤2 by omega)
  have h₅ := Nat.mul_le_mul_right b (show 1≤d by omega)
  have h₆ := Nat.mul_le_mul_right (d+1) (show 64≤b by omega)
  grind
end Contour


theorem comparisonShift {base : Nat} (hk : ℓ=2*p+κ)
    (hn : ℓ≤n) (hp : p≤n)
    (he : splitValue n b+2+μ≤chooseTwo ℓ+base)
    (hf : 8*chooseTwo p+8*p*κ≤8*μ+max (8*κ) ((κ+1)*(κ+1))) :
    8*splitValue n b+8*(p*(n-ℓ))+16 ≤
      8*splitValue n p+8*base+5*κ*κ+9 := by
  subst ℓ
  have h₁ := twiceChoose (2*p+κ);have h₂ := twiceChoose p
  have h₃ := twiceChoose (p+1)
  have h₄ := splitExact hp
  have h₅ := congrArg (p*·) (Nat.sub_add_cancel hn)
  have hs : 8*κ≤κ*κ+2*κ+9 := by
    have := Nat.mul_self_le_mul_self (show 0≤κ by omega)
    by_cases h : 3≤κ
    · have := congrArg (fun i => i*i) (Nat.sub_add_cancel h);grind
    have := Nat.mul_le_mul_left κ (show κ≤2 by omega)
    by_cases h : κ=2
    · subst κ;decide
    omega
  have := Nat.max_le.mpr ⟨hs,show (κ+1)*(κ+1)≤κ*κ+2*κ+9 by grind⟩
  grind

theorem deficitShift (hn : b≤n) (hp : p+t=b)
    (hw : 8*splitValue n b+8*(p*L₀)+16 ≤
      8*splitValue n p+8*E+5*κ*κ+9) (ht : κ≤2*t+7) :
    8*t*(n-b)+8*(p*L₀) ≤ 8*E+16*t*t+144*t+238 := by
  have h₁ := splitExact (show p≤n by omega)
  have h₂ := splitExact hn
  have h₃ := twiceChoose (p+1)
  have h₄ := twiceChoose (b+1)
  have h₅ := congrArg (t*·) (Nat.sub_add_cancel hn)
  have := Nat.mul_self_le_mul_self ht
  subst b
  grind

theorem noWideDeficit (hb : 64≤b) (hm : 3*b≤2*m)
    (ht : 1≤t) (hu : 2*t≤b)
    (hf : 8*t*m+8*σ≤8*E+16*t*t+144*t+238)
    (hj : E≤σ ∨ b≤3*t+7 ∧ 2*E≤2*σ+7*b) : False := by
  have hr := Nat.mul_le_mul_left t hm
  have hs := Nat.mul_le_mul_left t hu
  have hb' := Nat.mul_le_mul_left t hb
  rcases hj with h|⟨h₁,h₂⟩
  · by_cases ha : 3≤t
    · grind
    have := Nat.mul_le_mul_left t (show t≤2 by omega)
    grind
  grind



namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem wideContacts (hq : q≤6) (hb : 64≤b) : b≤p := by
  have hm := h.lengths
  have ht := h.wideActive hq hb h.trace.cost
  have he := h.reservePrice (by omega)
  have hc := h.trace.cost.chord
    (κ:=C.length-2*p) (by omega)
  have hr : splitValue n b+2+missing G (verts C)≤chooseTwo C.length+away R C := by
    unfold forcedPrice at he;omega
  have hs := comparisonShift (by omega : C.length=2*p+(C.length-2*p)) (by omega)
    (by omega) hr hc
  obtain ⟨hw,hb',_⟩ := h.wide hq hb
  apply Nat.le_of_not_gt;intro hp
  have hg := deficitShift (by omega) (Nat.add_sub_of_le (Nat.le_of_lt hp)) hs (by omega)
  apply noWideDeficit hb hb' (by omega) (by omega) hg
  by_cases hh : C.length<3*p
  · exact .inl (h.sharp (by omega) hh)
  have hx := h.volume
  have ha := Nat.mul_le_mul (show d+1≤7 by omega)
    (show n-C.length-(if 0<p then 1 else 0)≤b by omega)
  rw [Nat.mul_assoc 2 p] at hx
  exact .inr ⟨by omega,by omega⟩
end Scene

end
end MixedForest
