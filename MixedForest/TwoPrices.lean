import MixedForest.RimAlternation

/-! # Excluding deficient cycle contact below two odd paths -/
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


theorem EndsCharge.half (h : EndsCharge G S A I B p) (hp : 2≤p)
    (hc : card S=2*p+k) : 2*chooseTwo p+p*k≤2*missing G S := by
  have hw : card (diffV I B)=card (diffV I B) := rfl
  have hh := h.room hw
  have he := h.orientedCost hw hc
  have hm : gapLoss k (card (diffV I B))≤p*k := by
    unfold gapLoss
    split
    · exact Nat.mul_le_mul_right k hp
    rename_i hn
    by_cases h' : card (diffV I B)=0
    · rw [h',Nat.zero_mul];omega
    exact Nat.mul_le_mul hh.1 (by omega)
  rw [show 2*p*k=2*(p*k) by rw [Nat.mul_assoc]] at he
  omega

theorem underTwinOne (ht : 2≤t) (hp : 2≤p)
    (hc : 2*chooseTwo p+p*(2*t+1)≤2*μ)
    (he : 2*E≤(2*p+1)*(w+2))
    (hf : μ+(p+t)*(w+2)+1≤E+chooseTwo (p+t+1))
    (hg : 2*μ+2+2*(4*(p+t)+3)≤2*E+4*(p+t)+2) : False := by
  have hx := twiceChoose p
  have hy := twiceChoose (p+t+1)
  have hm : (2*t-1)*(w+2)+p*(p+2*t)+2≤(p+t)*(p+t+1) := by
    have hu := congrArg (·*(w+2)) (show 2*t-1+1=2*t by omega)
    grind
  have hn : p*(p+2*t)+4*(p+t)+6≤(2*p+1)*(w+2) := by grind
  have ha := Nat.mul_le_mul_left (2*p+1) hm
  have hb := Nat.mul_le_mul_left (2*t-1) hn
  have ho := Nat.le_trans hb (Nat.le_trans
    (Nat.le_of_eq (show (2*t-1)*((2*p+1)*(w+2))=(2*p+1)*((2*t-1)*(w+2)) by grind))
    (Nat.mul_le_mul_left (2*p+1) (show (2*t-1)*(w+2)≤(p+t)*(p+t+1) by omega)))
  have hh : (2*t-1)*(p*(p+2*t)+4*(p+t)+6)+(2*p+1)*(p*(p+2*t)+2)
      ≤ (2*p+1)*((p+t)*(p+t+1)) := by grind
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2*(2+j)-1=3+2*j by omega] at hh
  grind

theorem underTwinTwo (ht : 2≤t) (hp : 2≤p)
    (hc : 2*chooseTwo p+p*(2*t+2)≤2*μ)
    (he : E≤p*(w+1))
    (hf : μ+(p+t)*(w+1)+1≤E+chooseTwo (p+t+2))
    (hg : 2*μ+2+1*(4*(p+t)+4)≤2*E+4*(p+t)+2) : False := by
  have := twiceChoose p
  have := twiceChoose (p+t+2)
  have h₀ : 2*t*(w+1)≤2*p+3*t+t*t := by grind
  have h₁ : p*(p+2*t+1)+4≤2*p*(w+1) := by grind
  have := Nat.mul_le_mul_left p h₀
  have := Nat.mul_le_mul_left t h₁
  have h₂ : t*(p*(p+2*t+1)+4)≤p*(2*p+3*t+t*t) := by grind
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  grind


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h


theorem below (hp : 2≤p) (hl : p<b) :
    b=3 ∧ p=2 ∧ η=0 ∧ s=2 ∧ d=1 ∧ w=3 ∧ E=8 := by
  have hs := h.dimensions
  have hh := h.toEdgeResidual.params
  obtain ⟨hf,hg⟩ := h.prices
  simp only [reserveMargin,ite_true] at hf
  have ht : firstTax 2 w≤1 := by unfold firstTax;split <;> omega
  have hu : b≤p+1 := by
    apply Nat.le_of_not_lt; intro h'
    obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le (show p≤b by omega)
    obtain ⟨_,_,_,_,_,hc⟩ := h.charge
    have hy := hc.half hp (k:=2*t+s) (by omega)
    by_cases hd : d=2
    · have hz := (h.pay (by omega) (k:=2*p+1) (by omega) (by omega) (by omega)).1
      rw [hd,he,show s=1 by omega] at hf hg
      rw [hd] at hz
      rw [show s=1 by omega,←h.loss] at hy
      exact underTwinOne (by omega) hp hy hz (by omega) (by omega)
    rw [show d=1 by omega,he,show s=2 by omega] at hf hg
    rw [show s=2 by omega,←h.loss] at hy
    exact underTwinTwo (by omega) hp hy (h.exteriorAtOne (by omega) hp) (by omega) (by omega)
  rw [show b=p+1 by omega] at hf hg
  have hc := h.chord (k:=2+s) (by omega)
  by_cases hd : d=2
  · have hz := (h.pay (by omega) (k:=2*p+1) (by omega) (by omega) (by omega)).1
    rw [hd,show s=1 by omega] at hf hg
    rw [show s=1 by omega] at hc
    rw [hd] at hz
    have := twiceChoose p
    have := twiceChoose (p+1+1)
    simp at hc
    exfalso;grind
  have hz := h.exteriorAtOne (by omega) hp
  rw [show d=1 by omega,show s=2 by omega] at hf hg
  rw [show s=2 by omega] at hc
  simp at hc
  have := twiceChoose p
  have := twiceChoose (p+1+2)
  have h₀ : w+p+η≤5 := by grind
  have h₁ : w≠2 := by
    rintro rfl
    have hu : 4≤p*p := Nat.mul_le_mul hp hp
    grind
  rw [show p=2 by omega,show chooseTwo 2=1 by decide] at hc
  rw [show p=2 by omega] at hz
  unfold firstTax at hg
  split at hg <;> omega
end EdgeCycle

end
end MixedForest
