import MixedForest.AffineBounds

/-! # Endpoint comparisons for all four matching ranges -/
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

theorem basicNear (hq : 40≤q) (hd : 1≤d) (hu : d≤q) (ht : 0≤t) (ht' : t≤q) :
    capTest q d t (130*(q+2-d)) (2*q+0*t) (2*q+1*t) := by
  apply capInDepth _ _ hd hu <;>
    apply capInShift (X:=0) (Y:=1) (x:=2*q) (y:=2*q) (by decide) _ _ ht ht' <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind

theorem basicFar (hq : 40≤q) (hd : 1≤d) (hu : d≤q) (ht : q≤t) (ht' : t≤2*q) :
    capTest q d t (122*(q+2-d)) (2*q+0*t) (2*q+1*t) := by
  apply capInDepth _ _ hd hu <;>
    apply capInShift (X:=0) (Y:=1) (x:=2*q) (y:=2*q) (by decide) _ _ ht ht' <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind

theorem atJoint (hq : 40≤q) (hd : 1≤d) (hu : d≤q) (ht : q≤t) (ht' : t≤2*q) :
    capTest q d t (122*(q+2-d)) (2*q+1*t) (4*q+2*t) := by
  apply capInDepth _ _ hd hu <;>
    apply capInShift (X:=1) (Y:=2) (x:=2*q) (y:=4*q) (by decide) _ _ ht ht' <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind

theorem splitTail (hq : 40≤q) (hd : 1≤d) (hu : d≤q) (ht : q≤t) (ht' : t≤2*q) :
    capTest q d t (122*(q+2-d)) (3*q+0*t) (6*q+0*t) := by
  apply capInDepth _ _ hd hu <;>
    apply capInShift (X:=0) (Y:=0) (x:=3*q) (y:=6*q) (by decide) _ _ ht ht' <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind

theorem longRay (hq : 40≤q) (hd : 1≤d) (hu : d≤q) (ht : 2*q≤t) :
    capTest q d t (122*(q+2-d)) (2*q+0*t) (4*q+0*t) := by
  apply capInDepth _ _ hd hu <;>
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind

theorem outerRay (hq : 7≤q) (hd : 1≤d) (hu : d≤q) (ht : 12*q≤t) :
    capTest q d t (110*(q+2-d)) (2*q+0*t) (4*q+0*t) := by
  apply capInDepth _ _ hd hu <;>
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq <;> unfold capTest lamp wedge <;> grind


theorem asSingle {M u₀ : Nat} (h : dblCap d M fee (2*k) u₀) : firstCap d M fee k u₀ 1 := by
  unfold dblCap at h;unfold firstCap;grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h

theorem rayFirst (hh : 40≤q ∨ 8*q≤b) :
    firstCap (2*b) (crossRows q b η) (scaledCost n q b η E) q (min (2*q) (b-q)) 1 := by
  have hq := h.many;have hl:=h.long;have hd:=h.depth;have hm:=h.span
  let t:=2*b-4*q
  have ht : 4*q+t=2*b := by unfold t;omega
  have hn := h.norm
  apply asSingle
  by_cases hb : 8*q≤b
  · have hs := h.shorter hb
    apply h.viaCap (s:=110*(q+2-d)) ht (by omega) (by omega)
    have hp := outerRay (t:=t) hq hd hm (by omega)
    rw [show 2*min (2*q) (b-q)=4*q+0*t by omega]
    simpa using hp
  have hq' : 40≤q := by omega
  by_cases h₀ : t≤q
  · apply h.viaCap (s:=130*(q+2-d)) ht (by omega) (by omega)
    have hp := basicNear (t:=t) hq' hd hm (Nat.zero_le _) h₀
    rw [show 2*min (2*q) (b-q)=2*q+1*t by omega]
    simpa using hp
  have hs:=h.short (by omega)
  apply h.viaCap (s:=122*(q+2-d)) ht (by omega) (by omega)
  by_cases h₁ : t≤2*q
  · have hp := basicFar (t:=t) hq' hd hm (by omega) h₁
    rw [show 2*min (2*q) (b-q)=2*q+1*t by omega]
    simpa using hp
  have hp := longRay (t:=t) hq' hd hm (by omega)
  rw [show 2*min (2*q) (b-q)=4*q+0*t by omega]
  simpa using hp

theorem rayMargin (hq : 40≤q) (hb : 5*q≤2*b) (hb' : b≤3*q) :
    dblCap (2*b) (crossRows q b η) (scaledCost n q b η E) (3*q) (3*q) ∧
    firstCap (2*b) (crossRows q b η) (scaledCost n q b η E) (b-q) (2*(b-q)) 1 := by
  have hd:=h.depth;have hm:=h.span;have hs:=h.short hb
  let t:=2*b-4*q
  have ht : 4*q+t=2*b := by unfold t;omega
  constructor
  · apply h.viaCap (s:=122*(q+2-d)) ht (by omega) (by omega)
    have hp := splitTail (t:=t) hq hd hm (by omega) (by omega)
    rw [show 2*(3*q)=6*q+0*t by omega]
    simpa using hp
  apply asSingle
  apply h.viaCap (s:=122*(q+2-d)) ht (by omega) (by omega)
  have hp := atJoint (t:=t) hq hd hm (by omega) (by omega)
  rw [show 2*(2*(b-q))=4*q+2*t by omega,show 2*(b-q)=2*q+1*t by omega]
  exact hp
end Strip

end
end MixedForest
