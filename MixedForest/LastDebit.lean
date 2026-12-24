import MixedForest.CoreDebit

/-! # Missing pairs of the last, unpeeled component -/
namespace MixedForest
open EvenForest Classical
noncomputable section
open EvenForest.CycleBound

variable {q b η k w ξ h u j t m D μ E : Nat}

namespace CoreDebit
variable (a : CoreDebit q b η k w ξ h u j t m D μ E)
include a

theorem ratio : 20*(μ+1)<33*(k-1) := by
  obtain ⟨hj,hh,hm,ht⟩ := a.finalIndex
  subst j h m t
  have ha := a.many
  have hb := a.budget
  have hk := a.order
  have hw := a.width
  have h₀ := a.kept
  have hn := a.near
  have hd := a.upper
  have hr := a.room
  have hw' := widthInt ha hb a.flag hw a.before
  have h₁ : 20*D+43*w<33*(k-1)+20 := by
    by_cases he : 2*(q-1)≤w
    · have h' : D≤2*(b+1-q)+4 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0<w by omega)
        rw [Nat.add_mul] at hd ⊢;omega
      omega
    have ht : 5*D≤5*(2*(b+1-q)+1)+6*(q-1) := by
      by_cases hv : D≤2*(b+1-q)+1
      · omega
      obtain ⟨l,hL⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hv)
      rw [hL,Nat.add_mul] at hd
      have := Nat.mul_le_mul_left l hw
      omega
    omega
  have hp : μ+1+1≤D+E := by omega
  have hl := Nat.mul_le_mul_left (k-1) hp
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (show 0<k-1 by omega)
  have h₃ : 20*(μ+1)*(k-1-w)<33*(k-1)*(k-1-w) := by
    have h₄ : k-1-w+w=k-1 := by omega
    have := congrArg (20*(μ+1)*·) h₄
    have := congrArg (33*(k-1)*·) h₄
    grind
  exact Nat.lt_of_mul_lt_mul_right h₃

theorem ready (he : E≤w) : μ≤k-5 := by
  have ⟨hj,hh,hm,ht⟩ := a.finalIndex
  subst j h m t
  have h₁ := a.kept
  have h₂ := a.priceOutside
  have h₃ := a.room
  have hb : D≤7 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<w by have := a.width;omega)
    omega
  omega

end CoreDebit

end
end MixedForest
