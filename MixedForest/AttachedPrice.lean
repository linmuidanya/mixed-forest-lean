import MixedForest.EdgeOutside

/-! # Equality and the first two rows on the residual boundary -/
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


theorem fullRowAt {A B : VSet n} (ha : apart A B)
    (hd : ∀ i, A i → card (into G B i)≤p)
    (he : p*card A≤contacts G A B) (hx : A x) : card (into G B x)=p := by
  have hh := contactsMax (G:=G) (A:=without A x)
    (fun i hi => ha i hi.1) (fun i hi => hd i hi.1)
  have hm := hd _ hx
  rw [contacts_step G ha hx,←removeOneCard hx,Nat.mul_succ] at he
  omega

theorem strictMatch {A : VSet n} (h : OneNeighbor G A) (ha : apart A B)
    (hs : ∀ x, A x → card (into G B x)≤b)
    (he : ∀ x y, A x → A y → adj G x y →
      card (into G B x)+card (into G B y)+1<2*b)
    (hh : b*card A≤contacts G A B+countIn G A) : noCross G A A := by
  intro i j hi hj hij
  have hj' : without A i j := ⟨hj,(adjNe hij).symm⟩
  have hu : inside (without (without A i) j) A := fun _ hi => hi.1.1
  have ha' : apart (without A i) B := fun _ hi => ha _ hi.1
  have ht := matchPrice (A:=without (without A i) j) (k:=2*b)
    (G:=G) (B:=B)
    (fun i j l hi' hj hl => h _ _ _ (hu i hi') (hu j hj) (hu l hl))
    (fun _ hi' => ha _ (hu _ hi')) (fun x hx => by have := hs _ (hu _ hx);omega)
    (fun _ _ hi' hj adj => Nat.le_of_lt (he _ _ (hu _ hi') (hu _ hj) adj))
  specialize he i j hi hj hij
  rw [matchedEdgeCount h hi hj hij,contacts_step G ha hi,contacts_step G ha' hj',
    ←removeOneCard hi,←removeOneCard hj',Nat.mul_succ,Nat.mul_succ] at hh
  rw [Nat.mul_assoc] at ht
  omega

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem saturation (hd : d≤2) (hp : p≤b) (hb : 3≤b) (hs : s≤2)
    (hh : b*(w+d)≤E) :
    E=b*(w+d) ∧ noCross R (diffV (free u v) (verts C)) (diffV (free u v) (verts C)) ∧
    ∀ y, diffV (free u v) (verts C) y → card (into R (verts C) y)=b := by
  have hm := h.dimensions
  have hc : d=2 → 4*b+2*s<3*(2*b) ∨ 2*p+1≤2*b := by omega
  obtain ⟨he,hg⟩ := h.pay hd (by omega) (by omega) hc
  have h' : 2*E=2*b*(w+d) := by rw [Nat.mul_assoc] at he ⊢;omega
  obtain ⟨hl,h₁⟩ := hg h' (by omega)
  have ha : attached R (free u v) (verts C)=diffV (free u v) (verts C) :=
    equalSupport (fun _ hi => hi.1) (by omega)
  rw [ha] at h₁
  have h₂ := (h.lowTail hd).matching
  rw [ha] at h₂
  have hh' : apart (diffV (free u v) (verts C)) (verts C) := fun _ hi => hi.2
  have h₃ : ∀ i, diffV (free u v) (verts C) i → card (into R (verts C) i)≤b :=
    fun _ hi => Nat.le_trans (h.cap hi) hp
  have hj := strictMatch h₂ hh' h₃ (by
    intro i j hi hj he
    by_cases h₁ : d=1
    · exact (h.noTwo h₁ (ha.symm ▸ hi) hj he).elim
    have := h.paired hi hj he
    have := h.gap
    by_cases hp : b=3
    · have hr := h.stronger;have ht := h.toEdgeResidual.params; omega
    omega) (by rw [hm.2.2.2.2.2.2];omega)
  rw [hj.insideZero] at h₁
  rw [Nat.mul_assoc] at he
  exact ⟨by omega,hj,fun _ hi => fullRowAt hh' h₃ (by rw [hm.2.2.2.2.2.2];omega) hi⟩

theorem exteriorAtOne (hd : d=1) (hp : 2≤p) : E≤p*(w+1) := by
  have := (h.pay (by omega) (k:=2*p) (by omega) (by omega) (by omega)).1
  rw [hd,Nat.mul_assoc] at this;omega

theorem singletons (hd : d=1) (hp : 2≤p) (hk : k<p) (he : p*(w+1)≤E+k) :
    noCross R (diffV (free u v) (verts C)) (diffV (free u v) (verts C)) ∧
    p*card (diffV (free u v) (verts C))≤contacts R (diffV (free u v) (verts C)) (verts C)+k := by
  have hx := h.dimensions
  obtain ⟨l,z,e,hm,hy,hz,hl⟩ := h.layers (by omega) _ rfl
  have h₀ := h.pairCost (by omega) _ rfl (k:=2*p) (by omega) (by omega)
  specialize hl hd
  rw [hl,Nat.add_zero,hd] at hm
  rw [hd] at hz
  rw [←hm,Nat.mul_add] at he
  rw [Nat.mul_assoc] at h₀
  have := Nat.mul_le_mul_right z hp
  have ht : z=0 ∨ p+2*z≤p*z+2 := by
    cases z with
    | zero => exact .inl rfl
    | succ z =>
      right;have := Nat.mul_le_mul_right z hp
      rw [Nat.mul_succ p];omega
  have ha : attached R (free u v) (verts C)=diffV (free u v) (verts C) :=
    equalSupport (fun _ hi => hi.1) (by omega)
  have hn : noCross R (diffV (free u v) (verts C)) (diffV (free u v) (verts C)) :=
    fun _ _ hi hj hij => h.noTwo hd (ha.symm ▸ hi) hj hij
  rw [ha] at he
  have hE := h.exterior
  rw [hn.insideZero] at hE
  have : z=0 := by rw [←ha] at he;omega
  rw [this,Nat.mul_zero] at he
  exact ⟨hn,by omega⟩
end EdgeCycle

end
end MixedForest
