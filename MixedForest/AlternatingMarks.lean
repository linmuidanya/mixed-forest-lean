import MixedForest.ThreeAnchors

/-! # The residue with at least two spare marks -/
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


namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀


theorem outsideLoss (hu : inside U (verts C)) (hi : inside (diffV (verts C) U) I) :
    holes G U (outside (verts C))+away R C ≤
      card U*(n-C.length)+surcharge G R S W I := by
  have ha : apart U (outside (verts C)) := fun _ h h' => h' (hu _ h)
  have hw : inside W (outside (verts C)) := fun _ h => a₀.separation _ h
  have h₀ := contacts_split G hu (show apart (verts C) W from fun _ h h' => a₀.separation _ h' h)
  have h₁ := contactsIn G (T:=W) hi
  have h₂ := contactsIn G (T:=U) hw
  have h₃ := holesTotal G ha
  rw [contacts_comm G (verts C),contacts_comm G (diffV (verts C) U)] at h₀
  have he : card (outside (verts C))=n-C.length := by
    have := cardOutside (verts C);have := a₀.lengths;omega
  rw [he] at h₃
  rw [a₀.price.2]
  unfold surcharge
  omega

theorem rotateFails (hq : 3≤q) (hd : d=1) (hu : inside U (verts C))
    (hf : ∀ i,U i → ¬U (f i)) (he : C.length≤2*card U)
    (hw : 4≤n-C.length) (hc : ∀ i,U i → ∃ y,y∉C ∧ adj G y i) :
    2*card U*(n-C.length-1) ≤ 3*holes G U (outside (verts C)) := by
  apply Nat.le_of_not_gt;intro ht
  have hp : card (outside (verts C))=n-C.length := by
    have := cardOutside (verts C);have := a₀.lengths;omega
  have h₀ := a₀.height
  have h₁ := a₀.odds
  have ha : apart U (outside (verts C)) := fun _ h h' => h' (hu _ h)
  have hv := rotateOddBlocks a₀.mixed a₀.sizes (by omega) a₀.orbit
    (by omega) hu hf he ha (fun _ h h' => h h') (by omega) hc (by rw [hp];exact ht)
  exact a₀.avoids ((hv.lift a₀.lift.lift).rainbowCopy a₀.lift.full)

end Contour


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem rotation (h₀ : threeMarks n q b η C.length d p w) : False := by
  obtain ⟨hq,hd,hl,hp,hw,hi⟩ := h₀
  have ht := h.lengths
  have hm := h.trace.counts
  have hw' : w=0 := by omega
  have hc : Tariff C.length d p w p 1 0 3 1 4 0 := by
    unfold Tariff BridgeTest bridgeCap touchCap lightFee
    rw [hd,hw',hl]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.mul_one];omega
  have hr := h.byGamma (α:=3) (β:=1) (δ:=0) hc (.inl rfl)
  have he := h.trace.cost
  have ht' : inside (diffV (verts C) A) I := by
    intro i hi
    have hh := peakEquality he.inA he.inI he.leftGap
      (by rw [he.marks,he.left];omega)
    exact (hh _ hi.1).resolve_left hi.2
  have hd' := h.outsideLoss he.inA ht'
  have hh := h.rotateFails hq hd he.inA
    (fun i hi hv => he.leftGap _ hv (by rw [h.trace.ahead];exact ⟨_,hi,rfl⟩))
    (by rw [he.marks];omega) hw
    (fun i hi => ⟨x,h.trace.out,((h.trace.anchor ▸ hi : into G (verts C) x i)).2⟩)
  rw [he.marks] at hd' hh
  have := h.reservePrice (by omega)
  unfold circleAllowance comparisonRoom at hi
  omega
end Scene

end
end MixedForest
