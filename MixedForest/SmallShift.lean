import MixedForest.ExactRim

/-! # The four-position test at the smaller odd counts -/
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

theorem EndsCharge.thirdFloor {I : VSet n} (h : EndsCharge G S A I B p)
    (hp : 3≤p) (hm : 4*p≤card S) :
    p*card S≤2*missing G S+2*p := by
  let κ := card S-2*p
  let w := card (diffV I B)
  have hh := h.room (show card (diffV I B)=w by rfl)
  have hc : card S=2*p+κ := by unfold κ;omega
  have hi := h.orientedCost (show card (diffV I B)=w by rfl) hc
  have he : gapLoss κ w ≤ p*(κ+1-p) := by
    have h₀ := Nat.sub_add_cancel (by omega : p≤κ+1)
    unfold gapLoss
    split
    · have ha := Nat.mul_le_mul_left p hp
      have hb := Nat.mul_le_mul_right (κ-2*p) (show 2≤p by omega)
      have hh := Nat.sub_add_cancel (show 2*p≤κ by omega)
      have := congrArg (p*·) hh
      have := congrArg (p*·) h₀
      grind
    have hu := Nat.mul_le_mul_left (p-w) (show w≤κ+1-p by omega)
    have h₁ := Nat.sub_add_cancel hh.1
    have h₂ := Nat.sub_add_cancel (by omega : w≤κ+1)
    have h₃ := congrArg (w*·) h₂
    have h₄ := congrArg (w*·) h₀
    have hv := congrArg (w*·) h₁
    have h₅ := congrArg (·*(κ+1-p)) h₁
    grind
  have hg := congrArg (p*·) (Nat.sub_add_cancel (by omega : p≤κ+1))
  have hh' := twiceChoose p
  rw [hc]
  grind



theorem RimCase.third (h : RimCase c F q b η G C x f p w μ E)
    (hp : 3≤p) (hm : 4*p≤2*b+q+2) :
    p*(2*b+q+2)≤2*μ+2*p := by
  have hh := h.length
  obtain ⟨_,_,_,_,_,hc⟩ := h.orbit.charge h.peak (by omega) (A:=into G (verts C) x) rfl rfl
  rw [←h.count] at hc
  rw [←h.space.2.2.2,h.loss]
  exact hc.thirdFloor hp (by rw [h.space.2.2.2];omega)

theorem RimCase.sixLow (h : RimCase c F 2 6 η G C x f p w μ E)
    (ht : p≤4) : False := by
  have hW := h.firstLine
  have hw : rimWidth 2 6 η≤90 := by unfold rimWidth; omega
  have hE := h.account.1
  have hp := h.max
  have h₁ := h.chords.1 (by omega)
  have hh := Nat.mul_le_mul_left p (show w≤8 by omega)
  by_cases h₀ : w≤7
  · have := Nat.mul_le_mul_left p h₀;omega
  have := h.third (by omega) (by omega)
  omega

theorem RimCase.eightLow (h : RimCase c F 3 8 η G C x f p w μ E)
    (ht : p≤5) : False := by
  have hw : rimWidth 3 8 η≤156 := by unfold rimWidth;omega
  have hE := h.atCrossing
  have hp := Nat.mul_le_mul_left p hw
  have h₁ := h.chords.1 (by omega)
  have := h.third (by omega) (by omega)
  omega

theorem RimCase.nearLow (h : RimCase c F q b η G C x f p w μ E)
    (hq : 2≤q) (hb : 2*q+2≤b) :
    2*b+q+2 < 4*p ∧ rimWidth q b η ≤ b*(2*b+q+1) := by
  obtain ⟨hq',hb',he,_⟩ := h.toNoPairCase.params
  by_cases hp : 4≤q ∨ 3*q+3≤b
  · have hh := wideRim hq' hb' he (by omega)
    have := h.low (by omega)
    rw [Nat.mul_add b (2*b+q),Nat.mul_one]
    omega
  by_cases hx : b=2*q+2
  · subst b
    rcases show q=2 ∨ q=3 by omega with rfl|rfl
    · exact ⟨by apply Nat.lt_of_not_ge;intro ht;exact h.sixLow (by omega),
        by unfold rimWidth;omega⟩
    · exact ⟨by apply Nat.lt_of_not_ge;intro ht;exact h.eightLow (by omega),
        by unfold rimWidth;omega⟩
  have hh : rimWidth q b η ≤ b*(2*b+q) := by
    have := widthFormula (b:=b) hq' (by omega : η≤1)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 2*q+3≤b by omega)
    have := Nat.zero_le (v*v)
    rcases show q=2 ∨ q=3 by omega with rfl|rfl <;> grind
  have := h.low (by omega)
  rw [Nat.mul_add b (2*b+q),Nat.mul_one]
  omega


theorem RimCase.excludeNearQuad (h : RimCase c F q b η G C x f p w μ E)
    (hq : 2≤q) (hb : 2*q+2≤b) (hf : Quadruple F a d k) : False := by
  obtain ⟨hp,hD⟩ := h.nearLow hq hb
  have h₀ := h.cap.2
  have h₁ := h.largeFloor rfl (by omega)
  generalize he : 2*b+q+2-2*p=j₁ at h₁
  generalize hf' : 4*p-(2*b+q+2)=j₂ at h₁
  have ha : 2*b+q+1≤2*j₁*j₂ := by
    obtain ⟨u,hh⟩ := Nat.exists_eq_add_of_le (show 1≤2*j₁ by omega)
    obtain ⟨v,hu⟩ := Nat.exists_eq_add_of_le (show 1≤j₂ by omega)
    have := Nat.zero_le (u*v)
    rw [hh,hu]
    grind
  rw [show 2*b+q+2-2=2*b+q by omega] at h₁
  have hr : (2*b+q+2)*(2*b+q+1)<8*(μ+2) := by
    rw [Nat.mul_add (2*b+q+2) (2*b+q),Nat.mul_one];omega
  have hh := h.quad hf (h.enoughRows (by omega) (by omega))
  have h₃ := h.interpolate (k:=4) (a:=2*b+q+2) (d:=0) (by omega) (by omega)
  have h₄ := Nat.mul_le_mul_left (2*b+q+2) hD
  have h₅ := Nat.mul_lt_mul_of_pos_left hr (show 0<b by omega)
  grind

theorem withSevenQuad (hh : 7∈F) (he : ∃ d∈F, d%2=0 ∧ 4≤d ∧ d≤10)
    (hl : 11<F.sum) : ∃ a d k, Quadruple F a d k := by
  have h₁ : Unusable F 1 := ⟨[],F,.refl _,.inr (.inr rfl)⟩
  have hj : F.Perm ([7]++F.erase 7) := List.perm_cons_erase hh
  have h₄ : Unusable F 4 := ⟨_,_,hj,.inl rfl⟩
  have h₆ : Unusable F 6 := ⟨_,_,hj,.inr (.inl rfl)⟩
  have h₈ : Unusable F 8 := ⟨_,_,hj,.inr (.inr rfl)⟩
  obtain ⟨u,hu,h₀,h₂,h₃⟩ := he
  have hv : F.Perm ([u]++F.erase u) := List.perm_cons_erase hu
  rcases show u=4 ∨ u=6 ∨ u=8 ∨ u=10 by omega with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,fourSevenQuad hu hh (by omega)⟩
  · have h₅ : Unusable F 5 := ⟨_,_,hv,.inr (.inl rfl)⟩
    have h₇ : Unusable F 7 := ⟨_,_,hv,.inr (.inr rfl)⟩
    exact ⟨1,6,7,⟨by decide,by decide,by decide,by omega⟩,h₁,h₆,h₇,h₅,h₆,h₁⟩
  · have h₇ : Unusable F 7 := ⟨_,_,hv,.inr (.inl rfl)⟩
    have h₉ : Unusable F 9 := ⟨_,_,hv,.inr (.inr rfl)⟩
    exact ⟨1,8,9,⟨by decide,by decide,by decide,by omega⟩,h₁,h₈,h₉,h₇,h₈,h₁⟩
  · have h₇ : Unusable F 7 := ⟨_,_,hv,.inl rfl⟩
    exact ⟨1,7,8,⟨by decide,by decide,by decide,by omega⟩,h₁,h₇,h₈,h₆,h₇,h₁⟩

end
end MixedForest
