import MixedForest.InteriorPrice

/-! # Repeated two-step jumps and the two-end attachment test -/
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

def stay (A : VSet n) (f : Fin n → Fin n) (a : Nat) : VSet n :=
  fun i => A i ∧ A (jump f (2*a) i)

theorem Orbit.jumpRetained (h : Orbit G S C f) (ha : inside A (verts C))
    (hg : ∀ i∈C, f (g i)=i) (hr : card (diffV (forward f A) (forward g A))=r)
    (a : Nat) :
    card A≤card (stay A f a)+a*r := by
  induction a with
  | zero =>
    have he : stay A f 0=A := by funext i;simp [stay,jump]
    simp [he]
  | succ a ih =>
    let D := diffV (stay A f a) (stay A f (a+1))
    have hu : inside D (verts C) := fun _ hi => ha _ hi.1.1
    have ht : inside (forward (jump f (2*a+1)) D) (diffV (forward f A) (forward g A)) := by
      rintro _ ⟨i,hi,rfl⟩
      rw [jumpAdd]
      refine ⟨⟨_,hi.1.2,rfl⟩,?_⟩
      rintro ⟨j,hj,hj'⟩
      refine hi.2 ⟨hi.1.1,?_⟩
      rw [Nat.mul_succ,jumpAdd]
      change A (f (jump f 1 (jump f (2*a) i)))
      rw [←hj',hg _ (ha _ hj)]
      exact hj
    have hv := cardMono ht
    rw [h.jumpCard hu,hr] at hv
    have hi : inside (stay A f a) (unionV (stay A f (a+1)) D) := by
      intro i hi;exact or_iff_not_imp_left.mpr fun h => ⟨hi,h⟩
    have hx := cardMono hi
    rw [sizeDisjoint (show apart _ D from fun _ hi hz => hz.2 hi)] at hx
    rw [Nat.succ_mul];omega

theorem oddThreshold (hf : ∀ i∈F, i%2=1 → t≤i/2) :
    t*oddCount F≤matchingBudget F := by
  induction F with
  | nil => simp [oddCount,matchingBudget]
  | cons a F ih =>
    have hh := ih (fun i hi => hf i (by simp [hi]))
    have := hf a (by simp)
    rw [oddCount,matchingBudget,Nat.mul_add]
    rcases show a%2=0 ∨ a%2=1 by omega with he|he <;> rw [he] <;> simp <;> omega

theorem EdgeResidual.shortest (h : EdgeResidual c F q b η w R u v)
    (ht : 3∉F) :
    ∃ a J, 2≤a ∧ a*q≤b+1 ∧ F.Perm (2::(2*a+1)::J) ∧ 1<J.sum := by
  have hf := h.mixed.1
  have hp := List.perm_cons_erase h.pair
  obtain ⟨hh,ho,_⟩ := perm_parameters hp
  rw [matchingBudget,h.budget] at hh
  rw [oddCount,h.odds] at ho
  have hq := h.params
  have ha : ∃ k∈F.erase 2, k%2=1 ∧ k/2*q ≤ b+1 := by
    apply Classical.byContradiction; intro hn
    obtain ⟨k,hi,h₀⟩ := count_odd_pos.mp (show 0<oddCount (F.erase 2) by omega)
    obtain ⟨a,⟨i,hi,ho',had⟩,hl⟩ := leastIndex
      (fun a => ∃ i∈F.erase 2, i%2=1 ∧ i/2=a) ⟨k/2,k,hi,h₀,rfl⟩
    have hc := oddThreshold (F:=F.erase 2) (t:=a)
      (fun j hj hv => Nat.le_of_not_gt (fun h' => hl _ h' ⟨j,hj,hv,rfl⟩))
    rw [show oddCount (F.erase 2)=q by omega] at hc
    exact hn ⟨_,hi,ho',by rw [had];omega⟩
  obtain ⟨k,hk,hp',hl⟩ := ha
  have hh' := hp.trans ((List.perm_cons_erase hk).cons 2)
  have hr := hf k (hp.mem_iff.mpr (by simp [hk]))
  have h₀ : k≠3 := fun he => ht (he ▸ hp.mem_iff.mpr (by simp [hk]))
  have hs := perm_total hh'
  rw [List.sum_cons,List.sum_cons] at hs
  have hh : 2*(k/2)≤k/2*q := Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (show 2≤q by omega)
  exact ⟨k/2,_,by omega,hl,by rw [show 2*(k/2)+1=k by omega];exact hh',by omega⟩

end
end MixedForest
