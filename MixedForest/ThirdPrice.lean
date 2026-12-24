import MixedForest.ThirdCase

/-! # Evaluating the N−3 count at the crossover -/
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


theorem crossProduct (hk : k≤2*b) (h₀ : E≤k*w) (h₁ : E+2*b*w≤D+k*w) :
    2*b*E≤k*D := by
  by_cases h' : 2*b*w≤D
  · have := Nat.mul_le_mul_left k h'
    have := Nat.mul_le_mul_left (2*b) h₀
    grind
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h')
  have := Nat.mul_le_mul_right t hk
  have := congrArg (k * ·) ht
  have := congrArg (2*b * ·) ht
  have := Nat.mul_le_mul_left (2*b) h₁
  grind

namespace ThirdCase
variable (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
include h


theorem prices : 2*(μ+C.length+2)+2*chooseTwo C.length ≤ 2*(UsesColors c+μ) ∧
    2*(μ+C.length+2)+2*chooseTwo C.length+2*b*w ≤
      2*(UsesColors c+μ)+(rimWidth q b η+2*b) := by
  obtain ⟨hq,_,he,_,_⟩ := h.toNoPairCase.params
  have hw := widthFormula (b:=b) hq (by omega : η≤1)
  obtain ⟨h₃,h₄,_⟩ := h.toNoPairCase.palette
  have hl := h.space.2.2.1
  have hn := h.space.2.1
  have hs := splitExact (by omega : b≤n)
  have h₅ := twiceChoose (b+1)
  have h₆ := twiceChoose (2*b+q+2)
  have h₇ := twiceChoose C.length
  have hn' := congrArg (b * ·) hn
  rw [hl] at *
  grind

theorem interpolate (hk : 2≤k) (hp : 2*p≤k)
    (hp' : 2*p=k → 2*b+q+1<3*p) (hc : k≤2*b) :
    2*b*(2*(μ+C.length+2))≤k*(rimWidth q b η+2*b) := by
  have := h.prices
  have hh := h.account hk hp hp'
  rw [←h.space.2.2.1] at hh
  exact crossProduct (w:=w) hc (by omega) (by omega)

end ThirdCase

theorem oneNarrow (hp : 2≤p) (hc : 2*p≤b+1) (he : η=1 ∨ 4≤b)
    (hl : p*(2*b+2)≤2*μ+2*p+2) :
    (2*p+1)*(rimWidth 1 b η+2*b) < 2*b*(2*(μ+(2*b+2)+2)) := by
  have hb : rimWidth 1 b η≤b*b+5*b+6 := by unfold rimWidth;omega
  have hb' : b=3 → rimWidth 1 b η=28 := by
    intro h₃;have : η=1 := by omega
    subst b η;decide
  have := Nat.mul_le_mul_left (2*b) hl
  have := Nat.mul_le_mul_left (2*p+1) hb
  by_cases h₃ : b=3
  · have : p=2 := by omega
    specialize hb' h₃
    subst p b
    omega
  have hc' : 4≤b := by omega
  have h₀ : 0<(2*p+7)*b*b+5*b-(14*p*b+12*p+6) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hc'
    subst p b
    apply Nat.sub_pos_of_lt
    grind
  grind


theorem oneBroad (hp : 2≤p) (hb : p<b) (hc : b+2≤2*p)
    (hl : ∀ t, p+t=b → 8*chooseTwo p+8*p*(2+2*t) ≤
      8*μ+max (8*(2+2*t)) ((2+2*t+1)*(2+2*t+1))) :
    (2*p+1)*(rimWidth 1 b η+2*b) < 2*b*(2*(μ+(2*b+2)+2)) := by
  have hw : rimWidth 1 b η≤b*b+5*b+6 := by unfold rimWidth;omega
  have := Nat.mul_le_mul_left (2*p+1) hw
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hb)
  specialize hl t ht.symm
  have hh := twiceChoose p
  have := congrArg (b * ·) hh
  have := Nat.mul_le_mul_left b hl
  have hP : 0<t := by omega
  have h₀ : b ≥ 2*t+2 := by omega
  have hmax : (2+2*t+1)*(2+2*t+1) ≤ 8+12*t+4*t*t+1 := by grind
  have hcut : max (8*(2+2*t)) ((2+2*t+1)*(2+2*t+1)) ≤ 16+12*t+4*t*t := by
    have : t≤t*t := by simpa using Nat.mul_le_mul_left t hP
    grind
  have := Nat.mul_le_mul_left b hcut
  have hps := congrArg (p * ·) ht
  have hbs := congrArg (b * ·) ht
  have hbt := congrArg (t * ·) ht
  have hh' : (2*p+1)*(b*b+7*b+6)<2*b*(2*(μ+(2*b+2)+2)) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hP
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show t+2≤p by omega)
    subst b p t
    grind
  grind


theorem ThirdCase.low (h : ThirdCase c F 1 b η 𝒯 G C x f p w μ)
    (hb : p<b) : p≤1 ∧ b=2 ∧ w=6 ∧ μ=0 ∧ UsesColors c=24 := by
  have hn := h.space
  obtain ⟨hq,hb',he,ht,_⟩ := h.toNoPairCase.params
  have hl : C.length=2*b+2 := by omega
  by_cases hp : 2≤p
  · exfalso
    have hc := h.interpolate (k:=2*p+1) (by omega) (by omega) (by omega) (by omega)
    rw [hl] at hc
    obtain ⟨_,_,_,_,_,hd⟩ := h.charge
    have hh : card (verts C)=2*b+2 := by omega
    by_cases h' : 2*p≤b+1
    · have ha := hd.lowChord hp (by omega)
      rw [hh,←h.loss] at ha
      exact Nat.not_lt_of_ge hc (oneNarrow hp h' (by omega) ha)
    apply Nat.not_lt_of_ge hc (oneBroad hp hb (by omega) _)
    intro t ht
    rw [h.loss]; exact hd.chord (by omega)
  have hc := h.interpolate (k:=3) (by omega) (by omega) (by omega) (by omega)
  have hb₂ : b=2 := by
    have hmax : rimWidth 1 b η≤b*b+5*b+6 := by unfold rimWidth;omega
    rw [hl] at hc
    by_cases h₀ : 3≤b
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h₀
      subst b;grind
    omega
  have he₁ : η=1 := by omega
  have hcost := h.account (k:=3) (by omega) (by omega) (by omega)
  have ha := h.prices
  rw [hb₂,he₁,show rimWidth 1 2 1=18 by decide] at ha
  rw [show C.length=6 by omega,show chooseTwo 6=15 by decide] at ha
  rw [hb₂,show chooseTwo (2*2+1+1)=15 by decide] at hcost
  have hpalette := h.toNoPairCase.palette
  obtain ⟨_,_,hs⟩ := hpalette
  rw [hb₂,he₁,show chooseTwo (2*2+1+2)=21 by decide] at hs
  have := splitExact (by omega : 2≤n-1)
  rw [show chooseTwo (2+1)=3 by decide] at this
  omega

end
end MixedForest
