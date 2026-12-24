import MixedForest.GapTest

/-! # Testing contacts and gaps only when the coarse bounds need refinement -/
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

variable {fee loss slice width alloc j₀ margin W₀ center added : Nat}

def visitGaps (q b η ℓ d p cap : Nat) (hg he : Bool) :=
  (hg && he) ||
  eachBelow (min (ℓ-2*p) p+1) (fun w =>
    decide (w=0 ∧ 2*p<ℓ) || atGap q b η ℓ d p w cap hg he)

def atContact (q b η ℓ d p cap : Nat) (hg he : Bool) :=
  decide (4*p≤ℓ+2*(d+1) ∨ ((2≤d ∨ 3*q≤b) ∧ 3*p≤ℓ+3)) ||
    visitGaps q b η ℓ d p cap
      (hg || discounted q b d (fun δ => decide (dTest q b η ℓ d p (min (ℓ-2*p) p) δ 0)))
      (he || decide (coarseCore (2*b) (crossRows q b η) (p-b) (ℓ-p-b-(p-b))+
        4*(d+5)*(rimWidth q b η+2*b*d) ≤ 8*cap))

def limitDrop (q b s : Nat) :=
  if 5*q≤2*b then (11*s-1)/50 else (3*s-1)/10

def visitContacts (q b η d cap : Nat) (hg he : Bool) :=
  (hg && he) ||
    let s:=q+2-d
    let t:=limitDrop q b s
    eachBelow (s/2+t+1) (fun i => atContact q b η (2*b+s) d (b-t+i) cap hg he)


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem useGaps {hg he : Bool} (hcap : cap=feeAt q b η)
    (hd : hg=true → 3*E≤(4*q+2)*r)
    (hc : he=true → scaledCost n q b η E≤cap)
    (hs : visitGaps q b η ℓ d p cap hg he=true) : False := by
  simp only [visitGaps,Bool.or_eq_true,Bool.and_eq_true] at hs
  rcases hs with ⟨hg,he⟩|hs
  · exact h.restrict (hd hg) (admitAt h.many h.long (by have:=h.parity;omega)
      (hcap ▸ hc he))
  have hi := eachBelow.atIndex hs (m:=w) (by have:=h.width;have:=h.gaps;omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hi
  apply h.useGap hcap hd hc
  exact hi.resolve_left (fun hh => Nat.ne_of_gt (h.positive hh.2) hh.1)

theorem useContact {hg he : Bool} (hcap : cap=feeAt q b η)
    (hd : hg=true → 3*E≤(4*q+2)*r)
    (hc : he=true → scaledCost n q b η E≤cap)
    (hs : atContact q b η ℓ d p cap hg he=true) : False := by
  simp only [atContact,Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with (hv|⟨ha,hb⟩)|hs
  · have := h.high;omega
  · have := h.higher ha;omega
  apply h.useGaps hcap _ _ hs
  · intro hn
    rw [Bool.or_eq_true] at hn
    rcases hn with h'|h'
    · exact hd h'
    obtain ⟨δ,ha,hu,hg⟩ := discounted.applies h'
    rw [decide_eq_true_eq] at hg
    exact h.fromDirect (hg.smaller (by have:=h.width;have:=h.gaps;omega : w≤_))
      (Nat.zero_le _) hu ha
  intro hn
  rw [Bool.or_eq_true,decide_eq_true_eq] at hn
  exact hn.elim hc (fun h' => by have := h.coarsened;omega)

theorem maxLoss : b-p≤limitDrop q b (q+2-d) := by
  unfold limitDrop
  split
  · rename_i hh;have := h.short hh;omega
  have := h.norm;omega

theorem useContacts {hg he : Bool} (hcap : cap=feeAt q b η)
    (hd : hg=true → 3*E≤(4*q+2)*r)
    (hc : he=true → scaledCost n q b η E≤cap)
    (hs : visitContacts q b η d cap hg he=true) : False := by
  simp only [visitContacts,Bool.or_eq_true,Bool.and_eq_true] at hs
  rcases hs with ⟨hg,he⟩|hs
  · exact h.restrict (hd hg) (admitAt h.many h.long (by have:=h.parity;omega)
      (hcap ▸ hc he))
  have hi := h.width;have ht := h.cycle;have hx:=h.span
  let t := limitDrop q b (q+2-d)
  have hh : b-p≤t := h.maxLoss
  have hu := eachBelow.atIndex hs (m:=p-(b-t)) (by unfold t at *;omega)
  rw [show 2*b+(q+2-d)=ℓ by omega,show b-t+(p-(b-t))=p by omega] at hu
  exact h.useContact hcap hd hc hu
end Strip


def wideRatio (q b s d t : Nat) :=
  let α:=4*q+2
  let β:=α-3*(s+t)
  decide (3*(s+t)≤α) &&
    decide (α*(d+1)+2*β≤2*β*b) &&
    decide (2*α*(d+1)+β*s≤2*β*b) &&
    decide (2*α*(d+3)+β*s≤2*β*b+4*β) &&
    decide (3*α+2*β*(s+2*t)≤2*β*b) &&
    decide (2*α+β*(s+t)≤β*b)

def byDepth (q b η d cap : Nat) :=
  let s:=q+2-d
  let t:=limitDrop q b s
  visitContacts q b η d cap (wideRatio q b s d t)
    (decide (broadCap q b η d (s+t)≤8*cap))

def gateRow (q b η : Nat) := eachBelow q (fun i => byDepth q b η (i+1) (feeAt q b η))

def gateRange (q start len : Nat) :=
  eachBelow len (fun i =>
    let b:=start+i
    gateRow q b 1 && (decide (b<2*q+2) || gateRow q b 0))

theorem wideRatio.yes (hh : wideRatio q b s d t=true) :
    Prices q b s d t (4*q+2) (4*q+2-3*(s+t)) := by
  simp only [wideRatio,Bool.and_eq_true,decide_eq_true_eq] at hh
  constructor <;>omega


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem useDepth (hh : byDepth q b η d (feeAt q b η)=true) : False := by
  have hv:=h.maxLoss;have hs := h.span
  simp only [byDepth] at hh
  apply h.useContacts rfl _ _ hh
  · intro hn
    exact h.degreeByPrices (by omega) (by omega) (wideRatio.yes hn)
  intro hn
  rw [decide_eq_true_eq] at hn
  have he := h.broad (s:=q+2-d+limitDrop q b (q+2-d)) (by omega)
  omega

theorem checked (hh : gateRow q b η=true) : False := by
  have := h.depth;have := h.span
  have hc := eachBelow.atIndex hh (m:=d-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at hc
  exact h.useDepth hc

theorem checkedBetween (hh : gateRange q t k=true)
    (hl : t≤b) (hu : b<t+k) : False := by
  have hc := eachBelow.atIndex hh (m:=b-t) (by omega)
  simp only [Nat.add_sub_of_le hl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases h.parity with rfl|⟨rfl,hb⟩
  · exact h.checked hc.1
  exact h.checked (hc.2.resolve_left (by omega))
end Strip

end
end MixedForest
