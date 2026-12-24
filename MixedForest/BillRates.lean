import MixedForest.TwoBills

/-! # A failed family pays for its missing hub positions -/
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
variable {h0 π g0 ν α β γ k₀ : Nat}

def regularPool (C : WalkList n) (I B : VSet n) :=
  unionV (outside (verts C)) (middleRows I B)

def priceUnit (d p ℓ a h0 : Nat) :=
  min (min (min (2*a) (2*p-(d+1)))
    (min (2*(max h0 a-1)) (max h0 (2*a)-1)))
    (if 2≤d then 2*max a (p-ℓ/4)-(d+1) else 2*a)

theorem billLower (hj : t≤s+a) (hb : a≤b) :
    π*t≤π*s+2*k*a+(π-2*k)*b := by
  have h := Nat.mul_le_mul_left π hj
  rw [Nat.mul_add] at h
  have h' := Nat.mul_le_mul_right a (show π≤2*k+(π-2*k) by omega)
  rw [Nat.add_mul] at h'
  have := Nat.mul_le_mul_left (π-2*k) hb;omega


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem poolSize : card (regularPool C I B) = n-C.length+(p-w) := by
  have ht := cardList sp.turn.best.1.2.1
  have h₁ := cardOutside (verts C)
  have h₂ := sp.sharedCount
  have h₃ := partCardSplit (U:=regularPool C I B)
    (S:=outside (verts C)) (V:=middleRows I B)
    (fun i hi hi' => hi (sp.cost.inI i hi'.1)) (by intros;rfl)
  omega

theorem roomLoss (ha : ¬Roomy H A V (p+q) (2*q))
    (hc : n-C.length+(p-w) ≤ card (within (regularPool C I B) V)+τ) :
    ∃ j Y Y₀,3≤j ∧ j≤p+q ∧
      inside Y (outside (verts C)) ∧ inside Y₀ (middleRows I B) ∧
      inside Y V ∧ inside Y₀ V ∧
      n-C.length+(p-w)+1 ≤ card Y+card Y₀+j+τ ∧
      ∀ i, Y i ∨ Y₀ i → card (into H A i)+rowNeed (p+q) (2*q) j≤p := by
  apply Classical.byContradiction
  intro hn
  apply ha
  intro j hj hj' T ht
  apply Classical.byContradiction
  intro he
  let U := within (regularPool C I B) V
  let Z := diffV U T
  have hz := cardAfter U T
  have hu := within_split Z (outside (verts C))
  refine hn ⟨j, within Z (outside (verts C)), diffV Z (outside (verts C)),hj,hj',
    fun _ h => h.2,fun i h => h.1.1.1.resolve_left h.2,fun _ h => h.1.1.2,
    fun _ h => h.1.1.2,?_,?_⟩
  · change card U+τ≥_ at hc
    change card U≤card Z+_ at hz
    omega
  intro i hi
  have hv : Z i := hi.elim And.left And.left
  have : ¬card A<card (into H A i)+rowNeed (p+q) (2*q) j :=
    fun h => he ⟨i,hv.1.2,hv.2,h⟩
  rw [sp.cost.marks] at this;omega
end Spine


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem combineBills (hp : 1≤p) (ht : Trimmed G H ν)
    (hf : RowFee ℓ d p a h0 δ π)
    (hm : ∀i,W i → ¬highRow G (verts C) i → 4*card (into H (verts C) i)≤ℓ)
    (hb : δ=0 ∨ b<3*q ∧ d≤2)
    (he : ∀ i j,W i → W j → adj G i j →
      (δ=0 ∨ ¬highRow G (verts C) i ∧ ¬highRow G (verts C) j) →
      card (into G (verts C) i)+card (into G (verts C) j)+h0≤2*p)
    (hy : inside Y (outside (verts C)))
    (hx : ∀ i,W i → Y i → card (into H (verts C) i)+a≤p)
    (hy' : inside Y₀ (middleRows I B))
    (hx' : ∀ i,Y₀ i → card (into H (diffV (verts C) I) i)+k≤p)
    (hc : t≤card Y+card Y₀) :
    π*t ≤ 2*(circleAllowance n q b η C.length p w+ν+δ)+(π-2*k)*(p-w) := by
  have ha := h.pricedRows hf ht.1 hm hb he hy hx
  have hz := h.trace.regularBillOf ht.1 hy' hx'
  have hd := h.singleBill hp ht ha hz
  rw [←Nat.mul_assoc 2 k] at hd
  have hu := cardMono hy'
  have := h.trace.sharedCount
  have hg := billLower (π:=π) (k:=k) hc (show card Y₀≤p-w by omega)
  omega

theorem lightNormal (ht : Trimmed G H ν)
    (i) (_ : W i) (hs : ¬highRow G (verts C) i) : 4*card (into H (verts C) i)≤C.length := by
  have := h.lengths
  have := fewerInto (verts C) i ht.1
  unfold highRow at hs;omega

end Scene

end
end MixedForest
