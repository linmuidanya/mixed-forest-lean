import MixedForest.RestoreNumbers

/-! # The two induction budgets and host windows -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

/-- A smaller triangle budget forces a correspondingly smaller host.
All bounds refer to the integer host, including ties. -/
structure RestoreWindow (N d q n D : Nat) : Prop where
  first : 3*d+1 ≤ D
  triangle : D < 3*d+2 → n ≤ 3*d+2
  base : N+2*d ≤ D+4
  spokes : D+3 < N+2*d → N=2*d ∧ n ≤ N+5
  host : n ≤ 6*d+3
  second : D < max (3*d+8) (N+2*d+1) → n ≤ 2*d+q+9
  third : D < max (3*d+5) (N+2*d-1) → n ≤ 2*d+q+5+(if d=5 then 1 else 0)

theorem restoreWindow (h : RestoreData N d q b η) (hn : N ≤ n)
    (h1 : n+5 ≤ 2*N+ξ) (h2 : N+2*d ≤ n+2*b+L₀+1)
    (h3 : n+2*b+L₀ < N+2*d → N=2*d ∧ q=2 ∧ n ≤ N+5)
    (hl : D=min (3*N-12+ξ) (n+2*b-3+L₀))
    (ha : D+1 < 3*N) : RestoreWindow N d q n D := by
  have ho := h.order
  have hd : 5 ≤ d := h.range.1
  have he := h.range.2.1
  have he' := h.range.2.2.1
  have hb := h.range.2.2.2.2.1
  have hq := h.odds
  have hB : N + 2*d ≤ D+4 := by omega
  have hS : D+3 < N+2*d → N=2*d ∧ n ≤ N+5 := by omega
  have h₁ : 3*d+1 ≤ D := by omega
  have h₂ : D < 3*d+2 → n ≤ 3*d+2 := by omega
  refine ⟨h₁,h₂,hB,hS,?_,?_,?_⟩
  all_goals clear h3 h2 hS h₁ h₂ hB
  · omega
  · intro hsmall
    have ht : D≤N+2*d+2 := by omega
    clear hsmall
    omega
  intro hsmall
  split
  · next h5 =>
    subst d
    omega
  have ht : D ≤ N+2*d-2 := by omega
  clear hsmall
  omega

theorem restoreTrial (h : RestoreData N d q b η) (hn : N ≤ n)
    (hk : directPrice N b η n ≤ UsesColors c)
    (hj : N = J.sum+3) (ha : ¬HasRainbowCopy c (3::J))
    (h₁ : antiRamsey (n-1) J+1 ≤ directPrice (N-3) (b-1) η (n-1))
    (h₃ : antiRamsey (n-3) J+1 ≤ directPrice (N-3) (b-1) η (n-3)) :
    ∃ D, Trial c J N D ∧ RestoreWindow N d q n D ∧
      chooseTwo (N-2)+2 ≤ UsesColors c ∧ chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N := by
  have ⟨hd,he,he',_,hb,hq,_,_,_⟩ := h.range
  have ho := h.order
  unfold directPrice at *
  obtain ⟨ξ,hξ⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_max_left _ _) hk)
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_max_right _ _) hk)
  obtain ⟨hl1,hl2,hl3⟩ := restoreBounds h hn hξ hL
  obtain ⟨hs1,hs2⟩ := splitFirstDel (b:=b) (n:=n) (by omega) (by omega)
  revert h₁ h₃
  clear hk
  have hc : chooseTwo (N-2)=chooseTwo (N-3-2)+(3*N-12) := by
    have hx := nextChoose (N-3)
    have hy := nextChoose (N-4)
    have hz := nextChoose (N-5)
    rw [show N-3+1=N-2 by omega] at hx
    rw [show N-4+1=N-3 by omega] at hy
    rw [show N-5+1=N-4 by omega] at hz
    rw [show N-3-2=N-5 by omega]
    clear hl1 hl2 hl3 hL hξ hs1 hs2
    omega
  intro h₁ h₃
  let D := min (3*N-12+ξ) (n+2*b-3+L)
  have ht : Trial c J N D := by
    clear hl2 hl3
    refine ⟨hj,hn,ha,?_,?_⟩
    · clear h₃; omega
    · clear h₁; unfold D; omega
  clear h₁ h₃
  have h₀ : n ≤ UsesColors c := by
    clear hL hl3 hs1 hs2 hc
    have hY := twiceChoose (N-2)
    have hZ := Nat.mul_le_mul_right (N-2) (show 6 ≤ N-2 by omega)
    omega
  exact ⟨D,ht,restoreWindow h hn hl1 hl2 hl3 rfl (ht.notLarge h₀ (by omega)),by omega,by omega⟩

end
end MixedForest
