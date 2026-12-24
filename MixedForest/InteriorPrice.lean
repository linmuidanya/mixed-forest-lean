import MixedForest.AcrossComponents

/-! # Interpolation below the matching budget -/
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

variable {s : Nat}

/-- Multiply the two actual host prices in opposite proportions. No
fractional crossover or integer rounding is used. -/
theorem blendPrice (hq : 3≤q) (hb : k≤2*b) (_hg : 1≤d)
    (he : 2*E≤k*(w+d))
    (ha : μ+b*(w+d)+reserveMargin q η≤E+chooseTwo (b+s))
    (hc : 2*μ+2+d*(2*(2*b+s)+d-1)≤2*E+4*b+2*firstTax q w)
    (hm : D≤2*μ) :
    2*b*D + k*(4*q-2)+(2*b-k)*(2+d*(4*b+2*s+d-1))
      ≤ k*(b+s)*(b+s-1)+(2*b-k)*(4*b) := by
  rw [reserveMargin,ite_eq_right (by omega : q≠2)] at ha
  rw [firstTax,ite_eq_right (by omega : ¬(q=2 ∧ w=2))] at hc
  have hh : 2*μ+2*b*(w+d)+(4*q-2)≤k*(w+d)+2*chooseTwo (b+s) := by
    rw [Nat.mul_assoc];omega
  have hl : 2*μ+2+d*(4*b+2*s+d-1)≤k*(w+d)+4*b := by
    rw [show 4*b+2*s+d=2*(2*b+s)+d by omega];omega
  have h₁ := Nat.mul_le_mul_left k hh
  have h₂ := Nat.mul_le_mul_left (2*b-k) hl
  have h₃ := Nat.mul_le_mul_left (2*b) hm
  have hx : 2*chooseTwo (b+s)=(b+s)*(b+s-1) := by
    have := twiceChoose (b+s)
    rw [Nat.mul_sub,Nat.mul_one];omega
  rw [hx] at h₁
  rw [Nat.add_assoc (2*μ)] at h₂
  generalize 2+d*(4*b+2*s+d-1)=y at h₂ ⊢
  generalize 4*q-2=f₀ at h₁ ⊢
  generalize b+s-1=f₁ at h₁ ⊢
  have h₅ : 2*b-k+k=2*b := by omega
  have h₀ : k*(2*b*(w+d))=k*(k*(w+d))+(2*b-k)*(k*(w+d)) := by
    rw [←Nat.add_mul,Nat.add_comm k (2*b-k),h₅]
    grind
  have hj : k*(2*μ)+(2*b-k)*(2*μ)=2*b*(2*μ) := by
    rw [←Nat.add_mul,Nat.add_comm k (2*b-k),h₅]
  rw [Nat.mul_add k _ f₀,Nat.mul_add k (2*μ)] at h₁
  rw [Nat.mul_add,Nat.mul_add (2*b-k) (k*(w+d))] at h₂
  rw [Nat.mul_add k (k*(w+d)),←Nat.mul_assoc k (b+s)] at h₁
  omega

/-- The active exterior slope has only three possible forms. -/
def sideSlope (d : Nat) := if d=1 then 0 else if d=2 then 1 else d
def compatiblePrice (b p q s d D : Nat) :=
  let k := min (2*b) (2*p+sideSlope d)
  2*b*D + k*(4*q-2)+(2*b-k)*(2+d*(4*b+2*s+d-1))
    ≤ k*(b+s)*(b+s-1)+(2*b-k)*(4*b)

theorem priceSplit (hq : 3≤q) (hu : q≤4) (hs : 1≤s) (hd : 1≤d) (hh : s+d=q+1) :
    (q=3 ∧ ((s=1 ∧ d=3) ∨ (s=2 ∧ d=2) ∨ (s=3 ∧ d=1))) ∨
    (q=4 ∧ ((s=1 ∧ d=4) ∨ (s=2 ∧ d=3) ∨ (s=3 ∧ d=2) ∨ (s=4 ∧ d=1))) := by omega

theorem broadTest (hs : 1≤s) (hd : 1≤d) (hq : 3≤q) (hu : q≤4)
    (hh : s+d=q+1) (hp : 2≤p) (ht : 4≤t) :
    ¬compatiblePrice (p+t) p q s d (p*(p+2*t+s-1)) := by
  intro h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold compatiblePrice at h
  dsimp only at h
  have ha : sideSlope d≤4 := by unfold sideSlope;split;omega;split <;> omega
  rw [Nat.min_eq_right (by omega),show 2*(2+i+(4+j))-(2*(2+i)+sideSlope d)=
      (8-sideSlope d)+2*j by omega,show 2+i+2*(4+j)+s-1=9+i+2*j+s by omega,
      show 2+i+(4+j)+s-1=5+i+j+s by omega,
      show 4*(2+i+(4+j))+2*s+d-1=23+4*i+4*j+2*s+d by omega] at h
  rcases priceSplit hq hu hs hd hh with
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [sideSlope] at h <;> grind


def gapAllowance (k : Nat) := max (8*k) ((k+1)*(k+1))/8

set_option maxHeartbeats 1500000 in
theorem closeTest (hs : 1≤s) (hd : 1≤d) (hq : 3≤q) (hu : q≤4)
    (hh : s+d=q+1) (hp : 2≤p) (ht : 1≤t) (ht' : t≤3) (hb : 2*q≤p+t+1)
    (hμ : 8*chooseTwo p+8*p*(2*t+s)≤8*μ+max (8*(2*t+s)) ((2*t+s+1)*(2*t+s+1))) :
    ¬compatiblePrice (p+t) p q s d (2*μ) := by
  intro h
  have ha : chooseTwo p+p*(2*t+s)≤μ+gapAllowance (2*t+s) := by
    rw [Nat.mul_assoc 8 p] at hμ;unfold gapAllowance;omega
  let l := min (2*t) (sideSlope d)
  have hl : min (2*(p+t)) (2*p+sideSlope d)=2*p+l := by unfold l;omega
  have hk : 2*(p+t)-(2*p+l)=2*t-l := by omega
  unfold compatiblePrice at h
  dsimp only at h
  rw [hl,hk] at h
  have hz : 2*(p+t)*(p*(p+4*t+2*s-1))+(2*p+l)*(4*q-2)+
       (2*t-l)*(2+d*(4*(p+t)+2*s+d-1)) ≤
       (2*p+l)*(p+t+s)*(p+t+s-1)+(2*t-l)*(4*(p+t))+4*(p+t)*gapAllowance (2*t+s) := by
    have hv : p*(p+4*t+2*s-1)≤2*μ+2*gapAllowance (2*t+s) := by
      have he := twiceChoose p
      have h' := congrArg (p*·) (show p+4*t+2*s-1+1=p+4*t+2*s by omega)
      grind
    have hh' := Nat.mul_le_mul_left (2*(p+t)) hv
    rw [Nat.mul_add (2*(p+t)) (2*μ),←Nat.mul_assoc _ 2 (gapAllowance _),
      show 2*(p+t)*2=4*(p+t) by omega] at hh'
    omega
  clear h hμ ha hl hk
  let a := if q=4 then 3 else 2
  obtain ⟨i,hp'⟩ := Nat.exists_eq_add_of_le (show a≤p by unfold a;split <;> omega)
  have hao : 2≤a := by unfold a;split <;> omega
  rw [hp',show a+i+4*t+2*s-1=(a-1)+i+4*t+2*s by omega,
    show a+i+t+s-1=(a-1)+i+t+s by omega,
    show 4*(a+i+t)+2*s+d-1=4*(a+i+t)+2*s+(d-1) by omega] at hz
  unfold a l at hz
  clear hao hp' a l hp hb
  rcases priceSplit hq hu hs hd hh with
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rcases show t=1 ∨ t=2 ∨ t=3 by omega with rfl|rfl|rfl <;>
    simp [gapAllowance,sideSlope] at hz <;> grind


namespace EdgeCycle
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem potential (hq : 3≤q) (hp : 2≤p) (hu : p≤b) (hD : D≤2*μ) :
    compatiblePrice b p q s d D := by
  have hm := h.dimensions
  have h₀ := h.underBudget hq hu
  have h₁ : 2*E≤(2*p+sideSlope d)*(w+d) := by
    by_cases hd : d=1
    · have he := h.exteriorAtOne hd hp
      rw [hd,show sideSlope 1=0 by rfl,Nat.add_zero,Nat.mul_assoc]
      omega
    by_cases he : d=2
    · have hi := (h.pay (k:=2*p+1) (by omega) (by omega) (by omega) (by omega)).1
      rwa [show sideSlope d=1 by rw [he];rfl]
    rw [show sideSlope d=d by simp [sideSlope,he,hd]]
    exact h.unrestricted (by omega) (by omega) (by omega)
  unfold compatiblePrice
  apply blendPrice hq (Nat.min_le_left _ _) (by omega) _ h.prices.1 h.prices.2 hD
  rcases Nat.le_total (2*b) (2*p+sideSlope d) with he|he
  · rw [Nat.min_eq_left he,Nat.mul_assoc];omega
  rwa [Nat.min_eq_right he]

theorem minimumContacts (hq : 3≤q) : b≤p := by
  apply Nat.le_of_not_gt;intro hu
  have hh := h.toEdgeResidual.params
  have hm := h.dimensions
  have ht := h.stronger hq
  have hp : 2≤p := Nat.le_of_not_gt (fun h' => h.noSparse hq (by omega))
  obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show p≤b by omega)
  by_cases hb : 4≤t
  · obtain ⟨_,_,_,_,_,hc⟩ := h.charge
    have he := hc.half hp (k:=2*t+s) (by omega)
    rw [←h.loss] at he
    have hy := twiceChoose p
    have hz : p*(p+2*t+s-1)+p=p*p+p*(2*t+s) := by
      have := congrArg (p*·) (show p+2*t+s-1+1=p+2*t+s by omega)
      grind
    apply broadTest (d:=d) hm.2.1 (by omega) hq (by omega) (by omega) hp hb
    rw [←ht']
    exact h.potential (D:=p*(p+2*t+s-1)) hq hp (by omega) (by omega)
  have he := h.chord (k:=2*t+s) (by omega)
  apply closeTest (d:=d) hm.2.1 (by omega) hq (by omega) (by omega) hp (by omega) (by omega)
    (by omega) he
  rw [←ht']
  exact h.potential (D:=2*μ) hq hp (by omega) (by omega)
end EdgeCycle

end
end MixedForest
