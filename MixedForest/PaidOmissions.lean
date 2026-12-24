import MixedForest.Ratio

/-! # Offsetting the exterior deficit by the missing pairs on omitted indices -/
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

theorem payJoint (hs : 2≤s) (hw : w≤s+2*t) :
    gapLoss (s+2*t) w + 2*chooseTwo (min w (s+t)) ≤ (s+t)*(s+2*t) := by
  unfold gapLoss
  split
  · rename_i hh
    subst w
    have := Nat.mul_le_mul_right (s+2*t) (show 2≤s+t by omega)
    rw [Nat.min_eq_left (by omega)]
    have : chooseTwo 1=0 := rfl
    omega
  have he := congrArg (w*·) (Nat.sub_add_cancel (by omega : w≤s+2*t+1))
  by_cases hf : w≤s+t
  · rw [Nat.min_eq_left hf]
    have := twiceChoose w
    have := Nat.mul_le_mul_right (s+2*t) hf
    grind
  rw [Nat.min_eq_right (by omega)]
  have := twiceChoose (s+t)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show s+t≤w by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hs
  grind

theorem omissionWidth (hq : 40≤q) (hl : 2*q≤9*t) (hu : 3*t<q)
    (hs : s+d=q+2) (hd : 1≤d) :
    2*s*s+2*s*t+2*t+8*t*t+24*(s+t) ≤ 8*(4*q+2)+(13*q+3+8*d)*t := by
  have hh : 9*t≤3*q := by omega
  have ht : 8*t*t+2*q*q+10+17*t<4*q+11*q*t := by
    let line : Nat → Prop := fun z => 8*z*z+153*z+81*(2*q*q+10)<324*q+99*q*z
    have h₁ : line (2*q) := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold line;grind
    have h₂ : line (3*q) := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq;unfold line;grind
    have := bend (a:=8) (b:=153) (c:=81*(2*q*q+10)) (d:=324*q) (e:=99*q)
      h₁ h₂ hl hh
    grind
  have h₀ : s≤q+1 := by omega
  have := Nat.mul_le_mul h₀ h₀
  have := Nat.mul_le_mul_right t h₀
  have := Nat.mul_le_mul_right t hd
  grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem fewLost (hq : 40≤q) (ht : 2*q≤9*(b-p)) : Γ≤σ+1 := by
  have hd := h.depth;have hs:=h.norm;have hb:=h.long
  have hh := h.cycle;have hv:=h.width;have hp:=h.span
  have hu : touchCap ℓ p w+2≤p := by unfold touchCap;omega
  have hy : ℓ/4+d+2≤p := by omega
  let δ := if d=1 ∧ b<3*q then 1 else 0
  have hk : δ=0 ∨ b<3*q ∧ d≤2 := by unfold δ;split <;>omega
  have ha : Tariff ℓ d p w p 1 0 1 1 (1+1) δ := by
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · intro he;unfold lightFee;split <;>omega
    intro hz
    have hg : ℓ+3<3*p := by
      apply h.higher
      unfold δ at hz;split at hz <;>omega
    have hi : 3*bridgeCap ℓ p w 0 ≤ 2*ℓ := by unfold bridgeCap;omega
    have hj : 3*bridgeCap ℓ p w 1 ≤ 2*ℓ := by unfold bridgeCap;omega
    have hw : bridgeCap ℓ p w 2 ≤ 2*touchCap ℓ p w := by unfold bridgeCap;omega
    unfold BridgeTest;omega
  have := h.succPrice ha hk
  unfold δ at *;split at this <;> omega

theorem paid (hq : 40≤q) (ht : 2*q≤9*(b-p)) :
    Γ+6*(ℓ-p-b)≤a₀+2*(4*q+2) := by
  let s:=q+2-d
  let t:=b-p
  have hd:=h.depth;have hℓ:=h.cycle;have hs:=h.span
  have hn:=h.third;have hw:=h.width;have hb:=h.long
  have hp : p+t=b := by unfold t;omega
  have hu : s+d=q+2 := by unfold s;omega
  have hj := omissionWidth (t:=t) hq ht hn hu hd
  have he : ℓ-p-b=s+t := by omega
  have hm := h.saved
  rw [he] at hm
  have hh := payLess hp hu hs (by omega) (by have:=h.parity;omega) hm
  have hc := payJoint (t:=t) (s:=s) (w:=w) (by omega) (by omega)
  have hv := twiceChoose (s+t)
  have hg := h.fewLost hq ht
  have hi : b*(13*q+3)≤2*((3*b)*b+q*(q+3)) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have := Nat.mul_le_mul_left b hc
  have := congrArg (b*·) hv
  have := Nat.mul_le_mul_right t hi
  have := Nat.mul_le_mul_left b hg
  have := Nat.mul_le_mul_left b hj
  have := Nat.mul_le_mul_left η (show t≤b by omega)
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b)
  grind

theorem payout (hq : 40≤q) (ht : 2*q≤9*(b-p)) : 3*E≤(4*q+2)*r := by
  have hp := h.paid hq ht
  have hh := h.first
  have hl := h.robust
  have hb := h.base
  by_cases hx : r≤6
  · have := Nat.mul_le_mul_left (ℓ-p-b) hx;grind
  have := Nat.mul_le_mul_right (r-6) hl
  have := congrArg ((4*q+2)*·) (Nat.sub_add_cancel (show 6≤r by omega))
  have := congrArg ((ℓ-p-b)*·) (Nat.sub_add_cancel (show 6≤r by omega))
  grind

theorem degreeRay (hh : 40≤q ∨ 8*q≤b) : 3*E≤(4*q+2)*r := by
  have hs : q+2-d+d=q+2 := by have := h.span;omega
  rcases hh with hh|hh
  · by_cases ht : 2*q≤9*(b-p)
    · exact h.payout hh ht
    exact h.degreeByPrices hs (by omega : b≤p+(b-p))
      (interiorRates hh h.long h.depth hs (by omega))
  exact h.degreeByPrices hs (by omega : b≤p+(b-p))
    (broadRates h.many hh h.depth hs (Nat.le_of_lt (h.shorter hh)))
end Strip

end
end MixedForest
