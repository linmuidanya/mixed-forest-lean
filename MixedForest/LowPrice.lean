import MixedForest.CrossBan

/-! # Unrestricted comparison cut in the small exterior branch -/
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

def economical (q m E : Nat) : Prop := E≤8*q+5 ∨ 4*E≤5*(m+4)

structure LowRows (q b η m ξ E D : Nat) : Prop extends BridgeScale q b η m ξ where
  cost : economical q m E
  price : D+ξ+2+η≤E

namespace LowRows
variable (h : LowRows q b η m ξ E D)
include h

theorem base :
    b+q+3≤m ∧ 24≤m ∧ 14≤b ∧ η≤1 ∧ D<5*(b-2) ∧ D+12<2*(m+4) := by
  have hb := h.budget;have hq := h.many
  have hd := h.price
  have hf : η≤1 := by have := h.flag;omega
  have hu : m+4≤3*b := by have := h.upper;omega
  have he : E≤4*b+5 := by
    rcases h.cost with h|h <;> omega
  have hb' : 14≤b := by omega
  have hv : b+q+3≤m := by
    apply Classical.byContradiction; intro hh
    have hl := h.extra
    have h₁ := Nat.mul_le_mul_left b (show m+14≤b+3*q+2 by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b 14,Nat.mul_comm b 2] at h₁
    have h₂ : 11*b≤ξ := by omega
    omega
  refine ⟨hv,by omega,hb',hf,by omega,?_⟩
  rcases h.cost with ho|ho
  · have ht := h.toBridgeScale.proportional (show 1≤2 by decide) (by omega)
    omega
  omega

theorem finish (ha : a+η≤2) (hk : 2*q+a≤b) :
    D+8≤2*m ∧ D+1<m+2*(b-a-2) := by
  have hm := h.base
  have hu := h.upper; have hf := h.flag; have hq := h.many
  have ht := h.toBridgeScale.proportional (show 1≤1 by decide) (by omega)
  have ht' := h.toBridgeScale.proportional (show 1≤2 by decide) (by omega)
  have hp := h.price
  rcases h.cost with ho|ho <;> omega

theorem second (hd : m+4≤D+p)
    (he : 2*E≤(m+4)*p) :
    2≤p ∧ (p=2 → η=0 ∧ D+p=m+4 ∧ E=m+4) := by
  have hm := h.base
  have hp := h.price
  by_cases hl : p<2
  · have := Nat.mul_le_mul_left (m+4) (show p≤1 by omega)
    rw [Nat.mul_one] at this;omega
  refine ⟨by omega,?_⟩
  intro h;subst p;omega

theorem rare (hp : p≤6)
    (hb : (b-3)*k+m+4≤D+p) : (3+k)*p+2+η≤E := by
  have hm := h.base;have hd := h.price
  have h₁ := Nat.mul_le_mul_left k (show p≤b-3 by omega)
  rw [Nat.mul_comm k (b-3)] at h₁
  rw [Nat.add_mul,Nat.mul_comm k p,Nat.mul_comm p k];omega

theorem enough (hb : (b-2)*k≤D) :
    k≤4 ∧ 1+η+3*k+chooseTwo k<E := by
  have hm := h.base;have hd := h.price
  have hk : k≤4 := by
    by_cases h : 5≤k
    · have := Nat.mul_le_mul_left (b-2) h
      omega
    omega
  have := twiceChoose k
  have h₁ := Nat.mul_le_mul_left k hk
  have h₂ := Nat.mul_le_mul_right k (show 12≤b-2 by omega)
  rw [Nat.mul_comm k 4] at h₁
  omega
end LowRows


theorem cheapHubs (G : Graph n) (A : VSet n) (ha : 1≤card A) :
    ∃ B i p,card B=card A ∧ countIn G (outside B)≤countIn G (outside A) ∧
      B i ∧ card (into G (outside B) i)=p ∧
      (∀ j,B j → p≤card (into G (outside B) j)) ∧
      ∀ y, outside B y → degreeIn G (outside B) y≤p := by
  obtain ⟨e,⟨B,hb,he⟩,hmin⟩ := natMinimum (fun e =>
    ∃ B : VSet n,card B=card A ∧ countIn G (outside B)=e)
      ⟨_,A,rfl,rfl⟩
  obtain ⟨i₀,hi₀⟩ := cardPos (S:=B) (by omega)
  obtain ⟨p,⟨i,hi,hp⟩,hl⟩ := natMinimum (fun p =>
    ∃ i,B i ∧ card (into G (outside B) i)=p) ⟨_,i₀,hi₀,rfl⟩
  refine ⟨B,i,p,hb,he ▸ ?_,hi,hp,fun j hj => hl _ ⟨j,hj,rfl⟩,?_⟩
  · exact hmin _ ⟨A,rfl,rfl⟩
  intro y hy
  let T := plusRoot (without (outside B) y) i
  have hT : T i := .inl rfl
  have ht : card (outside T)=card A := by
    have := cardOutside T;have := cardOutside B
    have := removeOneCard hy
    have : card T=card (without (outside B) y)+1 :=
      rootedCard (show ¬without (outside B) y i from fun h => h.1 hi)
    omega
  have hT' : outside (outside T)=T := by funext v;apply propext;simp [outside]
  have ho := hmin _ ⟨outside T,ht,rfl⟩
  rw [hT'] at ho
  have hd : card (into G T i)≤p := by
    rw [←hp]
    exact cardMono (fun y h => ⟨(h.1.resolve_left (adjNe h.2).symm).1,h.2⟩)
  rw [intoEq G hT] at hd
  have hw : without T i=without (outside B) y := by
    funext z; apply propext;unfold T plusRoot without outside;grind
  have hmh := eraseCount G T i
  rw [hw] at hmh
  have := eraseCount G (outside B) y
  omega

theorem lowSeedFinish (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hr : rep c R) (ha : card A=b)
    (hh : LowRows q b η (n-b-4) ξ E (holes G A (outside A)))
    (hc : Changed G A R)
    (hy : inside Y (outside A)) (ht : Starts R A Y (allV n) η)
    (hf : ∀ K,inside K Y → card K=4 → ∀ i,A i → 2≤card (into R (diffV (outside A) K) i)) :
    False := by
  obtain ⟨K,B,J,L',m,hK,h4,_,hc',hl,hno⟩ := h.launch he hr ha hy ht
  have hm := cardSubtract (show inside K (outside A) from fun x hx => hy x (hK x hx))
  have hs := cardOutside A
  have hf' := hl.floor
  have hx := hh.finish hc' (by omega)
  have hy' := hh.base
  have := holesMono R (A:=A) (B:=outside A) (fun _ hi hh => hh hi)
    (U:=A) (fun _ hi => hi) (diff_in _ K)
  have := hc.total
  exact hno (hl.low (hf K hK h4) (by omega) (by omega) (by omega))

end
end MixedForest
