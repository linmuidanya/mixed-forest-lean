import MixedForest.Spine

/-! # Consecutive contacts after replacing a regular middle -/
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

def middleRows (I B : VSet n) : VSet n := fun i => I i ∧ B i


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp


theorem release (hi : I i) (hb : B i) (hY : inside Y (depths C A I B)) :
    spaced f (into G Y i) := by
  obtain ⟨j,hj,rfl⟩ := (show forward f A i by rwa [←sp.ahead])
  have hu := sp.cost.inA _ hj
  have hs : A (f (f j)) := by rw [←sp.behind];exact ⟨_,hb,rfl⟩
  obtain ⟨P,hP,he,hx,g,og,hagree⟩ := sp.turn.displaceSteps hu trivial sp.out
    ((show into G (verts C) x j by rwa [←sp.anchor]).2)
    ((show into G (verts C) x (f (f j)) by rwa [←sp.anchor]).2)
  have hn : f j∉P := by
    change ¬ verts P (f j)
    have hm : f j≠x := fun e => sp.out (e ▸ sp.turn.step hu)
    rw [hx];simp [plusRoot,without,hm]
  intro z hz hz'
  have ht := hY _ hz.1
  have h₁ : z≠j := fun h => ht.2 (.inl (h.symm ▸ hj))
  have h₂ : z≠f j := fun h => ht.2 (.inr (.inl (h.symm ▸ hi)))
  have h₃ : z∈P := by
    change verts P z
    rw [hx];simp [plusRoot,without,h₂,ht.1]
  have he' := hz'.2
  rw [hagree _ ht.1 h₁ h₂] at he'
  exact og.banNext (by rw [he];exact sp.wide) trivial hn ⟨h₃,hz.2⟩ he'

theorem sharedCount : card (middleRows I B)+w=p := by
  have := sizeIntersect I B;have := sp.counts.1;have := sp.cost.left;have := sp.cost.right
  unfold middleRows;omega

theorem noDeep (hy : inside Y (depths C A I B)) : card (into G Y x)=0 := by
  apply Nat.eq_zero_of_not_pos;intro hn
  obtain ⟨i,hi,he⟩ := cardPos hn
  have := hy _ hi
  exact this.2 (.inl (by rw [sp.anchor];exact ⟨this.1,he⟩))

theorem spareLimit (hy : inside Y (depths C A I B)) (hu : runs f Y≤w)
    (hi : i∉C ∨ middleRows I B i) :
    card (into G Y i) ≤ min (card Y) ((card Y+w)/2) := by
  have ha : inside Y (verts C) := fun _ h => (hy _ h).1
  have hs : 2*card (into G Y i)≤card Y+runs f Y := hi.elim
    (fun h => sp.turn.contactRuns sp.wide trivial h ha)
    (fun h => sp.turn.sparseIn ha (fun _ h' => h'.1) (sp.release h.1 h.2 hy))
  exact Nat.le_min.mpr ⟨cardMono (fun _ h => h.1),by omega⟩
end Spine

end
end MixedForest
