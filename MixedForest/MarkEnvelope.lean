import MixedForest.ChargeWindow

/-! # The width of a positive shortage -/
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

theorem payLess (hp : p+t=b) (hc : s+d=q+2) (hd : d≤q) (hq : 1≤q)
    (he : η≤1) (hw : payment q b η d p w σ τ) :
    b*(4+2*η+s+(3*b+4*d)*t+2*σ)+(q+2)*(q+1)*t ≤
      b*(s*s+3*t*t+gapLoss (s+2*t) w+2*τ)+2*η*t := by
  unfold payment at hw
  simp only [show 2*b+q+2-d=2*b+s by omega,
    show 2*b+s-2*p=s+2*t by omega,show p-b=0 by omega] at hw
  have hr := widthFormula (b:=b) hq he
  have := congrArg (p*·) hr
  have := congrArg (b*·) (twiceChoose p)
  subst b
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  have : s=a+2 := by omega
  subst s
  grind

theorem lossQuad : 4*gapLoss κ w≤(κ+1)*(κ+1)+8 := by
  unfold gapLoss;split
  · have := Nat.zero_le ((κ-3)*(κ-3))
    by_cases hh : κ≤3
    · have : κ=0 ∨ κ=1 ∨ κ=2 ∨ κ=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤κ by omega)
    grind
  by_cases h : w≤κ+1
  · have hh := Nat.sub_add_cancel h
    generalize κ+1-w=z at *
    rcases Nat.le_total z w with h|h
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [←hh];grind
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [←hh];grind
  rw [Nat.sub_eq_zero_of_le (by omega)];simp

theorem shortage (hp : p+t=b) (hc : s+d=q+2) (hd : d≤q) (hq : 7≤q)
    (he : η≤1) (hw : payment q b η d p w 0 1) :
    (12*b+16*d)*b*t+4*q*(q+3)*t+2*b*s ≤
      b*(5*s*s+1+16*t*t+(4*s+4)*t) := by
  have h := Nat.mul_le_mul_left 4 (payLess hp hc hd (by omega) he hw)
  have := Nat.mul_le_mul_left b (lossQuad (κ:=s+2*t) (w:=w))
  have := Nat.mul_le_mul_right t he
  grind


def shortageLine (q b d s t : Nat) :=
    (12*b+16*d)*b*t+4*q*(q+3)*t+2*b*s ≤
      b*(5*s*s+1+16*t*t+(4*s+4)*t)

theorem halfDrop (hc : s+d=q+2) (hd : 1≤d) (hs : 2≤s) (hq : 7≤q)
    (hb : 2*q≤b) (ht : s+2*(d+1)+4*t≤2*b)
    (hw : shortageLine q b d s t) : 2*t<s := by
  unfold shortageLine at hw
  have hh : b*(10*q+6)≤4*b*b+4*q*(q+3) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have := Nat.mul_le_mul_right t hh
  have := Nat.mul_le_mul_right (b*t) ht
  have := Nat.mul_le_mul_right (b*t) (show 10*s≤10*q+24*d+10 by omega)
  apply Nat.lt_of_not_ge;intro ha
  have := Nat.mul_le_mul_left (5*b*s) ha
  have := Nat.mul_le_mul_left b hs
  grind

theorem shortageShift (hq : 7≤q) (hb : 2*q≤b)
    (hw : shortageLine q b d s t) (hg : b*(k+4*s+4) ≤ (12*b+16*d)*b+4*q*(q+3)) :
    k*t+2*s ≤ 5*s*s+1+16*t*t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
  have := Nat.mul_le_mul_right t hg
  unfold shortageLine at hw
  grind

theorem shortageBend {a b m : Nat} (ht : 2*t≤s)
    (hb : b*t+2*s ≤ 5*s*s+1+16*t*t)
    (hl : 16*(2*a*s)*(2*a*s)+4*m*m*(5*s*s+1)<8*m*m*s+2*m*b*(2*a*s))
    (hu : 16*(m*s)*(m*s)+4*m*m*(5*s*s+1)<8*m*m*s+2*m*b*(m*s)) : m*t<a*s := by
  apply Nat.lt_of_not_ge;intro hx
  have := bend (a:=16) (b:=0) (c:=4*m*m*(5*s*s+1)) (d:=8*m*m*s) (e:=2*m*b)
    (l:=2*a*s) (u:=m*s) (x:=2*m*t) (by grind) (by grind) (by grind)
    (by have := Nat.mul_le_mul_left m ht;grind)
  have := Nat.mul_le_mul_left (4*m*m) hb
  grind


theorem allDrop (hc : s+d=q+2) (hd : 1≤d) (hs : 2≤s) (hq : 7≤q)
    (hb : 2*q≤b) (ht : s+2*(d+1)+4*t≤2*b)
    (hw : shortageLine q b d s t) :
    10*t<3*s ∧ (5*q≤2*b → 50*t<11*s) ∧ (8*q≤b → 10*t<s) := by
  have hhalf := halfDrop hc hd hs hq hb ht hw
  have hx : b*(26*q+6+16*d)≤(12*b+16*d)*b+4*q*(q+3) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  refine ⟨?_,?_,?_⟩
  · by_cases hh : 8≤s
    · let k:=22*s-8
      have hk : k+8=22*s := by unfold k;omega
      have hh' := shortageShift hq hb hw
        (Nat.le_trans (Nat.mul_le_mul_left b (show k+4*s+4≤26*q+6+16*d by omega)) hx)
      apply shortageBend (a:=3) (m:=10) (by omega) hh' <;>
        have := congrArg (·*s) hk <;>
        obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hh <;> grind
    have hh' := shortageShift hq hb hw
      (Nat.le_trans (Nat.mul_le_mul_left b (show 25*s+4*s+4≤26*q+6+16*d by omega)) hx)
    apply shortageBend (a:=3) (m:=10) (by omega) hh' <;>
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hs <;> grind
  · intro hb'
    have hx' : b*(158*q+24+80*d)≤5*((12*b+16*d)*b+4*q*(q+3)) := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hb'
      have := congrArg (fun u => u*u) hi
      have := congrArg (·*(158*q+24)) hi
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq
      grind
    by_cases hh : 8≤s
    · let k:=27*s-10
      have hk : k+10=27*s := by unfold k;omega
      have hh' := shortageShift (k:=k) hq hb hw (by
        have := Nat.mul_le_mul_left b (show 5*(k+4*s+4)≤158*q+24+80*d by omega);grind)
      apply shortageBend (a:=11) (m:=50) (by omega) hh' <;>
        have := congrArg (·*s) hk <;>
        obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hh <;> grind
    have hh' := shortageShift (k:=30*s) hq hb hw (by
      have := Nat.mul_le_mul_left b (show 5*(30*s+4*s+4)≤158*q+24+80*d by omega);grind)
    apply shortageBend (a:=11) (m:=50) (by omega) hh' <;>
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hs <;> grind
  intro hb'
  have hh' := shortageShift (k:=80*s) hq hb hw (by
    have := Nat.mul_le_mul_left b (show 80*s+4*s+4≤12*b+16*d by omega);grind)
  have h := shortageBend (a:=1) (m:=10) (by omega) hh' (by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hs;grind) (by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hs;grind)
  omega



namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀

theorem deficit (hq : 7≤q) (hs : s+d=q+2) :
    10*(b-p)<3*s ∧ (5*q≤2*b → 50*(b-p)<11*s) ∧
    (8*q≤b → 10*(b-p)<s) ∧ 3*(b-p)<q ∧
    C.length-p-b>0 ∧ 3*(C.length-p-b)≤4*q+2 := by
  have ht := a₀.lengths
  have hh := a₀.params
  have hm := a₀.high hq
  by_cases hp : b≤p
  · omega
  obtain ⟨A,I,B,_,_,hr⟩ := a₀.contactFrame
  have hg := a₀.bound hr rfl (σ:=0) (a₀.shallowExcess hq (δ:=1) (by omega))
  have hx := shortage (by omega : p+(b-p)=b) hs ht.2.1 hq (by omega) hg
  have hh' := allDrop (t:=b-p) (b:=b) hs ht.1 (by omega) hq hh.2.1 (by omega) hx
  by_cases h : 9≤q
  · omega
  omega
end Contour

end
end MixedForest
