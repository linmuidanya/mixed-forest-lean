import MixedForest.LocalPrice

/-! # From row prices to a pair of global charges -/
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

theorem intoMono (G : Graph n) (i : Fin n) (h : inside A B) :
    card (into G A i)≤card (into G B i) := cardMono (fun _ h' => ⟨h _ h'.1,h'.2⟩)


namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀


theorem assess (ht : Tariff C.length d p w limit unit shift α β γ δ)
    (hh : δ=0 ∨ b<3*q ∧ d≤2) (hi : inside U (verts C)) (hj : inside T (verts C))
    (hv : ∀ y,W y → ContactBill C.length p w limit unit shift
      (card (into G U y)) (card (into G (verts C) y)) (card (into G T y))) :
    α*contacts G W U+β*contacts G W T+γ*(countIn G W+partCost R S)+
      β*shift*card (outside S) ≤ β*limit*(n-C.length)+γ*δ := by
  have hd := a₀.lengths
  have hs : Rates G (verts C) W (fun y => α*card (into G U y)+β*card (into G T y))
      d (β*limit) γ δ := by
    refine ⟨hh.imp_right (fun h => a₀.noTwo h.1 h.2),?_,
      fun i h => (hv _ h).basic ht,?_,?_,?_⟩
    · intro h;apply a₀.toShortWindow.shallow;have := a₀.height;omega
    · intro h y _ ho
      have he : ∀ A : VSet n, inside A (verts C) → card (into G A y)=0 := by
        intro A hA;apply Nat.eq_zero_of_not_pos;intro h'
        obtain ⟨v,hv,he⟩ := cardPos h'
        exact ho ⟨_,hA _ hv,he⟩
      rw [he U hi,he T hj,Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
      exact ht.2.2.1 h
    · intro h y hy ho
      unfold highRow at ho
      have hl := (hv _ hy).lite ht (Or.inl h) (by omega)
      rwa [lightFee,ite_eq_right (by omega : d≠1)] at hl
    intro i j hi' hj' he h₀ h₁
    rcases h₁ with h₁|h₁
    · exact (hv _ hi').bridge ht (hv _ hj') h₁
        (by have := a₀.band.pair i j hi' hj' he;omega)
    have h₁' : d=1 := h₀.resolve_right (fun h => h₁.1 h.1)
    by_cases hδ : δ=0
    · exact (hv _ hi').bridge ht (hv _ hj') hδ
        (by have := a₀.band.pair i j hi' hj' he;omega)
    unfold highRow at h₁
    have h₂ := (hv _ hi').lite ht (Or.inr hδ) (by omega)
    have h₃ := (hv _ hj').lite ht (Or.inr hδ) (by omega)
    unfold lightFee at h₂ h₃;rw [ite_eq_left h₁'] at h₂ h₃;omega
  have hu : apart W U := fun _ h h' => a₀.separation _ h (hi _ h')
  have ht' : apart W T := fun _ h h' => a₀.separation _ h (hj _ h')
  have hr := hs.sum a₀.band hd.1 (((contactTally G hu).mul α).add ((contactTally G ht').mul β))
  have := Nat.mul_le_mul_right (card (outside S)) ht.1
  have := Nat.mul_le_mul_left γ a₀.lift.external
  rw [show n-C.length=card W+card (outside S) by omega]
  grind
end Contour



namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem touched (hy : W y) (ht : 0<card (into G (unionV I B) y)) :
    card (into G (verts C) y) ≤ touchCap C.length p w := by
  have := (h.trace.flagged h.peak (h.separation _ hy)).2.2 ht
  have := h.top hy
  have := h.lengths
  unfold touchCap;omega

theorem actualDegree (ht : Tariff C.length d p w b 1 1 α β α δ)
    (hh : δ=0 ∨ b<3*q ∧ d≤2) :
    α*surcharge G R S W I + β*(2+η+advance n q b η) ≤
       β*countIn R (outside L)+α*δ := by
  have hi := h.trace.cost.inI
  have hv := h.targets.1
  have hm : ∀ y,W y → ContactBill C.length p w b 1 1
      (card (into G I y)) (card (into G (verts C) y)) (card (into G L y)) := by
    intro y hy
    refine ⟨(h.trace.flagged h.peak (h.separation _ hy)).1,h.top hy,?_,intoMono _ _ hv,?_⟩
    · rw [←h.cut.amount];exact cardMono (fun _ h' => h'.1)
    intro hl
    have ha : inside I (unionV I B) := fun _ h=>.inl h
    have ht' := intoMono G y ha
    refine ⟨h.touched hy (by omega),?_⟩
    have hi' : apart (into G L y) (into G I y) :=
      fun _ hL hI => h.targets.2 _ hL.1 hI.1
    have hu : inside (unionV (into G L y) (into G I y)) (into G (verts C) y) :=
      fun _ hc => hc.elim (fun h' => ⟨hv _ h'.1,h'.2⟩) (fun h' => ⟨hi _ h'.1,h'.2⟩)
    have he := cardMono hu;rw [sizeDisjoint hi'] at he;omega
  have hs := h.assess ht hh hi hv hm
  have hl := h.lengths;have hb := h.params
  rw [show n-C.length=card W+card (outside S) by omega] at hs
  have := Nat.mul_le_mul_left β h.used
  have := congrArg (fun t => β*t*card (outside S)) (Nat.sub_add_cancel (by omega : 1≤b))
  unfold surcharge;grind

theorem byLoss (ht : Tariff C.length d p w p unit 0 α β (α+β) δ)
    (hh : δ=0 ∨ b<3*q ∧ d≤2) (hu : inside U (unionV I B))
    (hf : ∀ y,W y → card (into G U y)≤unit) :
    α*surcharge G R S W U + β*away R C ≤ β*(p*(n-C.length))+(α+β)*δ := by
  have hi : inside U (verts C) :=
    fun _ h' => onUnion h.trace.cost.inI h.trace.cost.inJ _ (hu _ h')
  have hm := h.assess (U:=U) (T:=verts C) ht hh hi (fun _ h=>h)
    (fun y hy => ⟨hf _ hy,h.top hy,h.top hy,Nat.le_refl _,fun ht =>
      ⟨h.touched hy (Nat.lt_of_lt_of_le ht (intoMono G y hu)),Nat.le_refl _⟩⟩)
  rw [h.price.2]
  unfold surcharge;grind

theorem byGamma (ht : Tariff C.length d p w p 1 0 α β (α+β) δ)
    (hh : δ=0 ∨ b<3*q ∧ d≤2) :
    α*surcharge G R S W I + β*away R C ≤ β*(p*(n-C.length))+(α+β)*δ :=
  h.byLoss ht hh (fun _ h => .inl h)
    (fun _ hw => (h.trace.flagged h.peak (h.separation _ hw)).1)

theorem byOmega (ht : Tariff C.length d p w p 2 0 α β (α+β) δ)
    (hh : δ=0 ∨ b<3*q ∧ d≤2) :
    α*surcharge G R S W (unionV I B) + β*away R C ≤ β*(p*(n-C.length))+(α+β)*δ :=
  h.byLoss ht hh (fun _ h=>h)
    (fun _ hw => (h.trace.flagged h.peak (h.separation _ hw)).2.1)
end Scene

end
end MixedForest
