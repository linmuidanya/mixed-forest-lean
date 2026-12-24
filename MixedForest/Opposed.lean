import MixedForest.MarkedLoss

/-! # The excess-anchor bound with one vertex to attach -/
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

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem otherCharge (hd : d=1) (ht : 3∉F) (hk : 2*b+s=2*p+k)
    (hp : 1≤p) :
    ∃ a, 2≤a ∧ a*q≤b+1 ∧ 2*E≤2*p+max 3 (2*a*k)*w := by
  obtain ⟨a,J,ha,hb,hf,hu⟩ := h.toEdgeResidual.shortest ht
  obtain ⟨g,_,rfl,hg,_,hc⟩ := h.charge
  have hr := hc.room rfl
  have hh := h.dimensions
  let A := attached R (free u v) (verts C)
  have hx : A x := by
    obtain ⟨i,hi⟩ := cardPos (show 0<card (into R (verts C) x) by rw [←h.count];omega)
    exact ⟨⟨h.peak.1,h.peak.2.1⟩,i,hi⟩
  have h₀ : noCross R A A := fun _ _ hi hj he => h.noTwo hd hi hj.1 he
  have hc' := contactsMax (A:=without A x) (B:=verts C) (G:=R) (k:=a*k)
    (fun _ i => i.1.1.2) (fun _ hi => by
      have he := (h.stayForbidden hd hf ha hu hg hc rfl hi.1.1 (Ne.symm hi.2)).1
      let r := card (diffV (forward f (into R (verts C) x)) (forward g (into R (verts C) x)))
      have hrs : r≤k := by unfold r;omega
      have hs := Nat.mul_le_mul_right (k-r) ha
      have hj := congrArg (a*·) (Nat.sub_add_cancel hrs)
      rw [Nat.mul_add] at hj
      unfold r at *
      omega)
  obtain ⟨l,z,e,hm,he,hz,hl⟩ := h.layers (by omega) A rfl
  specialize hl hd
  have hh' : apart A (verts C) := fun _ hi => hi.1.2
  rw [contacts_step R hh' hx,h₀.insideZero,←h.count] at he
  rw [←removeOneCard hx] at hm
  have h₁ := Nat.mul_le_mul_right z (show 3≤max 3 (2*a*k) by omega)
  have h₂ := Nat.mul_le_mul_right (card (without A x)) (show 2*a*k≤max 3 (2*a*k) by omega)
  rw [hd] at hz hm
  refine ⟨a,ha,hb,?_⟩
  rw [show w=card (without A x)+z by omega,Nat.mul_add]
  have h₃ := Nat.mul_assoc 2 (a*k) (card (without A x))
  rw [←Nat.mul_assoc 2 a k] at h₃
  omega

theorem noOverLast (hd : d=1) (ht : 3∉F) (hq : 3≤q) (hp : b<p) : False := by
  have hw := h.spare
  have hb := h.stronger hq
  have hh := h.dimensions
  have hc := h.spacing
  obtain ⟨k,hk⟩ : ∃ k,2*b+s=2*p+k := ⟨_,(Nat.add_sub_of_le hc).symm⟩
  obtain ⟨a,ha,hu,he⟩ := h.otherCharge hd ht hk (by omega)
  have hj := h.chord hk
  have hl := h.prices.1
  have h₀ := h.range
  rw [reserveMargin,ite_eq_right (show q≠2 by omega)] at hl
  have hy : (q=3 ∧ s=3 ∧ k=1 ∧ p=b+1) ∨
      (q=4 ∧ s=4 ∧ k=2 ∧ p=b+1) ∨ (q=4 ∧ s=4 ∧ k=0 ∧ p=b+2) := by omega
  have hs := twiceChoose (b+s)
  have ht' := twiceChoose p
  rw [Nat.mul_add,hd,Nat.mul_one] at hl
  rcases hy with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals simp only [Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.mul_one,Nat.one_mul] at *
  all_goals
   have hw' : 3≤w := by
    by_cases hz : w=2
    · subst w
      have hj' := h.prices.2
      simp [hd,firstTax,Nat.mul_add] at hj'
      omega
    omega
  all_goals try
    have hv := Nat.mul_le_mul_right w (show max 3 (2*a)≤b by omega)
    have := Nat.mul_le_mul_left b hw
    omega
  · have hv := Nat.mul_le_mul_right w (show max 3 (2*a*2)≤b+1 by omega)
    have h₁ := Nat.mul_le_mul_left (b-1) hw'
    have h₂ := Nat.mul_le_mul_right w (show 1≤b by omega)
    rw [Nat.one_mul] at h₂
    rw [Nat.sub_mul b 1 w,Nat.one_mul] at h₁
    rw [Nat.add_mul,Nat.one_mul] at hv
    omega
  · have hv := Nat.mul_le_mul_left (2*b-3) hw'
    rw [Nat.sub_mul (2*b) 3 w,Nat.mul_assoc] at hv
    rw [show max 3 0=3 by omega] at he
    omega
end EdgeCycle

end
end MixedForest
