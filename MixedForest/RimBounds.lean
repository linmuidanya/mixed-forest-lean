import MixedForest.OpeningCap

/-! # An exact cycle and the two inequalities for its palette -/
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


/-- A maximum row, with all the contacts counted in the same representative. -/
structure RimCase (c : Coloring n) (F : List Nat) (q b η : Nat)
    (G : Graph n) (C : WalkList n) (x : Fin n) (f : Fin n → Fin n)
    (p w μ E : Nat) : Prop extends NoPairCase c F q b η where
  model : rep c G
  orbit : Orbit G (allV n) C f
  length : C.length=2*b+q+2
  peak : Peak G (allV n) C x
  width : w=card (outside (verts C))
  loss : μ=missing G (verts C)
  total : E=contacts G (outside (verts C)) (verts C)
  count : p=card (into G (verts C) x)
  many : 2≤p
  independent : noCross G (outside (verts C)) (outside (verts C))
  attached : ∀ z, z∉C → hasRoot G (verts C) z

theorem NoPairCase.exact (a₀ : NoPairCase c F q b η) (hi : internalRep c 𝒯 G)
    (hf : crossCount c 𝒯+1≤𝒯.length) (hc : longestCycle G (allV n) C)
    (he : C.length=2*b+q+2) :
    ∃ P x f p w μ E, RimCase c F q b η G P x f p w μ E := by
  obtain ⟨_,_,_,hl,hn⟩ := a₀.params
  obtain ⟨P,x,hP,hx,-⟩ := getPeak hc (by rw [cardAll];omega)
  have hp := hc.2 _ hP.1
  have hq := hP.2 _ hc.1
  obtain ⟨f,hf'⟩ := oriented hP
  obtain ⟨hg,hr⟩ := a₀.singlePart hi hf hP.1 (by omega)
  obtain ⟨h₀,h₁,y,hy,hd⟩ := a₀.independentAtRim hr hg hP.1 (by omega)
  refine ⟨P,x,f,_,_,_,_,a₀,hr,hf',by omega,hx,rfl,rfl,rfl,rfl,?_,h₀,h₁⟩
  exact Nat.le_trans hd (hx.2.2 P hP y trivial hy)

namespace RimCase
variable (h : RimCase c F q b η G C x f p w μ E)
include h

theorem space : 2≤w ∧ n=2*b+q+2+w ∧ C.length+2=F.sum ∧ card (verts C)=2*b+q+2 := by
  have := cardOutside (verts C)
  have := cardList h.orbit.best.1.2.1
  have := h.width
  have := h.length
  obtain ⟨_,_,_,_,_⟩ := h.toNoPairCase.params
  omega

theorem second : ∃ y, y∉C ∧ x≠y := by
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (h.width ▸ h.space.1 : 2≤card (outside (verts C)))
  by_cases h' : x=u
  · exact ⟨v,hv,by grind⟩
  · exact ⟨u,hu,h'⟩

theorem cap : p+evenCount F≤b+1 ∧ p≤b := by
  obtain ⟨y,hy,hne⟩ := h.second
  have hd := upperRimContact h.model h.mixed h.sizes h.avoids h.orbit h.peak.2.1 hy hne
    (by rw [←h.count];exact h.many) h.space.2.2.1
  have := count_even_pos.mpr h.mixed.2.2
  rw [h.budget,←h.count] at hd
  omega

theorem max : E≤p*w := by
  rw [h.total,h.width,h.count]
  exact contactsMax (fun _ hx hy => hx hy)
    (fun z hz => h.peak.2.2 C h.orbit.best z trivial hz)

theorem account :
    μ+2≤E ∧ splitValue n b+2+η+μ≤chooseTwo (2*b+q+2)+E := by
  have hE := contactsAll G (verts C)
  rw [repSize h.model,h.independent.insideZero,←h.total] at hE
  have hc := missingEq G (verts C)
  rw [←h.loss,h.space.2.2.2] at hc
  obtain ⟨_,_,_⟩ := h.toNoPairCase.palette
  omega

theorem chords :
    (4*p≤2*b+q+3 → p*(2*b+q+2)≤2*μ+2*p+2) ∧
    ∀ t, p+t=b → 8*chooseTwo p+8*p*(q+2+2*t) ≤
      8*μ+Nat.max (8*(q+2+2*t)) ((q+3+2*t)*(q+3+2*t)) := by
  have hp := h.many
  have hb := h.cap.2
  have he := h.length
  obtain ⟨g,J,_,_,_,hc⟩ := h.orbit.charge h.peak (by omega) (A:=into G (verts C) x) rfl rfl
  rw [←h.count] at hc
  have hh := h.space.2.2.2
  rw [h.loss]
  constructor
  · intro h'
    rw [←hh]
    exact hc.lowChord hp (by omega)
  · intro t ht
    rw [show q+3+2*t=q+2+2*t+1 by omega]
    exact hc.chord (by omega)

end RimCase


/-- Twice the hub count times the real crossover surplus. -/
def rimWidth (q b η : Nat) : Nat := b*b+(2*q+3)*b+((q+2)*(q+1)-2*η)

theorem widthFormula (hq : 1≤q) (he : η≤1) :
    rimWidth q b η + 2*η=b*b+(2*q+3)*b+(q+2)*(q+1) := by
  have := Nat.mul_le_mul (show 3≤q+2 by omega) (show 2≤q+1 by omega)
  unfold rimWidth;omega

/-- Evaluate a nonnegative slope at the true crossover even for an integral ceiling.
The constant may be nonzero if the maximum row was counted separately. -/
theorem RimCase.interpolate (h : RimCase c F q b η G C x f p w μ E)
    {a d k : Nat} (h₁ : a≤k*b) (h₂ : k*E≤a*w+d) :
    2*b*k*(μ+2)≤a*rimWidth q b η+2*b*d := by
  obtain ⟨hq,_,he,_,_⟩ := h.toNoPairCase.params
  have hw := widthFormula (b:=b) hq (by omega : η≤1)
  obtain ⟨h₃,h₄⟩ := h.account
  have hn := h.space.2.1
  have hs := splitExact (by omega : b≤n)
  have h₅ := twiceChoose (b+1)
  have h₆ := twiceChoose (2*b+q+2)
  have hn' := congrArg (b * ·) hn
  have hc : 2*b*w + 2*(μ+2) ≤ rimWidth q b η + 2*E := by grind
  have hl := Nat.mul_le_mul_left k hc
  by_cases h' : 2*b*w≤rimWidth q b η
  · have := Nat.mul_le_mul_left a h'
    have := Nat.mul_le_mul_left k h₃
    have := Nat.mul_le_mul_left (2*b) (Nat.le_trans ‹k*(μ+2)≤k*E› h₂)
    grind
  · have := Nat.mul_le_mul_left b hl
    have := Nat.mul_le_mul_left (2*b) h₂
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h')
    have := Nat.mul_le_mul_right t h₁
    have := congrArg (a * ·) ht
    have := congrArg (k*b * ·) ht
    grind

theorem RimCase.atCrossing (h : RimCase c F q b η G C x f p w μ E) :
    2*b*(μ+2)≤p*rimWidth q b η := by
  simpa using h.interpolate (k:=1) (a:=p) (d:=0) (by simpa using h.cap.2) (by simpa using h.max)

end
end MixedForest
