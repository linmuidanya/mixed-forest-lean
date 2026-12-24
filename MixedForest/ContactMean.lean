import MixedForest.MarkedWalk

/-! # A simultaneous price for every ordinary block -/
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

/-- The rows need only be exposable two at a time. -/
def pairStop (G : Graph n) (W A : VSet n) (k : Nat) :=
  ∀ i j, W i → W j → i≠j →
    ¬Packs G (fun v => A v ∨ v=i ∨ v=j) [k,2]

structure RowTests (G : Graph n) (W A : VSet n) (k : Nat) : Prop where
  apart' : apart W A
  tile : Tiles G A [k]
  deny : pairStop G W A k

theorem Stopped.tests (h : Stopped G W A k) : RowTests G W A k := by
  refine ⟨h.apart',h.full,?_⟩
  intro i j hi hj _ he
  apply h.blocked
  exact he.mono (by intro z hz;rcases hz with hz|rfl|rfl
                    · exact .inr hz
                    · exact .inl hi
                    · exact .inl hj)

theorem RowTests.shift (h : RowTests G W A k) (hk : 2≤k) (hx : W x) (hy : W y) (hne : x≠y)
    (hh : k/2<card (into G A x)) :
    card (into G A x)+2*card (into G A y)≤3*(k/2) := by
  obtain ⟨P,hp,hl,he⟩ := h.tile.first (by omega)
  have hu : x∉P := fun hi => h.apart' _ hx (he ▸ hi : A x)
  have hv : y∉P := fun hi => h.apart' _ hy (he ▸ hi : A y)
  have ht (i) := hitsInto (G:=G) (x:=i) (P:=P) (S:=A) (by rw [he];intro _ h;exact h)
  have := ordinaryWeights (pathWiden hp (T:=fun v => A v ∨ v=x ∨ v=y) (fun _ h => .inl h))
    (.inr (.inl rfl)) (.inr (.inr rfl)) hu hv hne hl hk (h.deny _ _ hx hy hne) (by have := ht x;omega)
  have := ht x;have := ht y;omega

theorem meanRule {a z : Nat} (h : t<a) (ha : a≤3*t) (hz : 2≤z) :
    a+(3*t-a)/2*z≤t*(z+1) := by
  let y := (3*t-a)/2
  have h₀ : y≤t := by unfold y;omega
  have h₁ := Nat.mul_le_mul_right (z-2) h₀
  rw [Nat.mul_sub,Nat.mul_sub] at h₁
  rw [Nat.mul_add,Nat.mul_one]
  change a+y*z≤_
  have hy := Nat.mul_le_mul_left y hz
  have ht := Nat.mul_le_mul_left t hz
  unfold y at *
  omega

theorem RowTests.mean (h : RowTests G W A k) (hk : 2≤k) (hw : 3≤card W) :
    contacts G W A≤k/2*card W := by
  by_cases hh : ∃ x, W x ∧ k/2 < card (into G A x)
  · obtain ⟨x,hx,hd⟩ := hh
    have h₀ := removeOneCard hx
    have ht (y) (hy : without W x y) := h.shift hk hx hy.1 hy.2.symm hd
    have hb := contactsMax (G:=G) (A:=without W x) (B:=A)
      (k:=(3*(k/2)-card (into G A x))/2) (fun _ h' => h.apart' _ h'.1)
      (by intro i hi;have := ht i hi;omega)
    obtain ⟨y,z,hy,_,_⟩ := twoVerts (A:=without W x) (by omega)
    have hm := meanRule (z:=card (without W x)) hd (by have := ht _ hy;omega) (by omega)
    rw [contacts_step G h.apart' hx,show card W=card (without W x)+1 by omega]
    omega
  exact contactsMax h.apart' (fun x hx => Nat.le_of_not_gt fun h => hh ⟨_,hx,h⟩)

theorem RowTests.light (h : RowTests G W A k) (hk : 2≤k) :
    ∃ U, inside U W ∧ card W≤card U+1 ∧ ∀ x, U x → card (into G A x)≤k/2 := by
  apply manyLowRows
  intro x y hx hy hn
  by_cases hu : card (into G A x)≤k/2
  · exact .inl hu
  have := h.shift hk hx hy hn (Nat.lt_of_not_ge hu)
  omega

end
end MixedForest
