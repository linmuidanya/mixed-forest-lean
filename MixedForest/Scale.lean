import MixedForest.Prune

/-! # Finite inequalities for the large-host reduction
These are sufficient bounds for a separate quadratic-order argument.
No eventual anti-Ramsey theorem is a dependency.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

variable {a b g t s d N r : Nat}

def far (N n : Nat) := 64 * N * N ≤ n

structure Scale (a g t n : Nat) : Prop where
  odd : 1 ≤ a
  budget : 2*g + 4 ≤ t
  length : t ≤ 3*g + 5
  large : far (2*a+1+t) n

theorem Scale.main (h : Scale a g t n) :
    2*a+1+t < n ∧ a+g ≤ n ∧ 1 ≤ n := by
  have := h.odd
  have := h.budget
  have h0 := h.large
  unfold far at h0
  have := Nat.le_mul_of_pos_left (2*a+1+t) (show 0 < 2*a+1+t by omega)
  rw [Nat.mul_assoc] at h0
  omega

theorem Scale.after (h : Scale a g t n) (hs : s ≤ 20*a) :
    far t (n-s) ∧ t < n-s := by
  have ht := h.large
  have ht' := h.budget
  unfold far at *
  have h0 : t ≤ t*t := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 64*t*t + 20*a ≤ 64*(2*a+1+t)*(2*a+1+t) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  rw [Nat.mul_assoc 64 t] at *
  omega

theorem squareCap (h : a+1 ≤ N) : chooseTwo (a+1) ≤ N*N := by
  have := chooseMonotone h
  have ht := twiceChoose N
  omega

theorem Scale.lowMargin (h : Scale a g t n) (hs : s ≤ 20*a) :
    2*chooseTwo (a+g+1) + 2*(t * (g + stepDegree n + s)) + 3*t < 2*(g*n)+n := by
  let N := 2*a + 1 + t
  have ht := h.budget
  have hq := h.length
  have hs' : t * (g+s) ≤ 10*(N*N) := by
    rw [← Nat.mul_left_comm]
    exact Nat.mul_le_mul (by unfold N;omega) (by unfold N;omega)
  have he := squareCap (a:=a+g) (N:=N) (by unfold N;omega)
  have hx : t ≤ N*N := Nat.le_trans (by unfold N;omega : t ≤ N)
    (Nat.le_mul_of_pos_left _ (by unfold N;omega))
  have hr : 20*(t*stepDegree n) ≤ t*n + 19*t := by
    rw [Nat.mul_left_comm, Nat.mul_comm 19 t, ← Nat.mul_add]
    exact Nat.mul_le_mul_left t (by unfold stepDegree;omega)
  have hu := Nat.mul_le_mul_right n hq
  rw [Nat.add_mul,Nat.mul_assoc] at hu
  have hn : 64*(N*N) ≤ n := by rw [← Nat.mul_assoc];exact h.large
  rw [show g + stepDegree n + s = g+s+stepDegree n by omega,Nat.mul_add t]
  omega

theorem Scale.highMargin (h : Scale a g t n) (hs : s ≤ 20*a)
    (hd : 4*d ≤ 3*n) :
    chooseTwo (a+g+1) + a*s + t*s + t + d ≤ n := by
  let N := 2*a + 1 + t
  have ht := h.budget
  have hs' : (a+t)*s ≤ 10*(N*N) := by
    rw [← Nat.mul_left_comm]
    exact Nat.mul_le_mul (by unfold N;omega) (by unfold N;omega)
  rw [Nat.add_mul] at hs'
  have he := squareCap (a:=a+g) (N:=N) (by unfold N;omega)
  have hx : t ≤ N*N := Nat.le_trans (by unfold N;omega : t ≤ N)
    (Nat.le_mul_of_pos_left _ (by unfold N;omega))
  have hn : 64*(N*N) ≤ n := by rw [← Nat.mul_assoc];exact h.large
  omega

theorem Scale.commonMargin (h : Scale a g t n) (hs : s ≤ 20*a)
    (hd : 3*n < 4*d) : n + s + 2*a + 4*t ≤ 2*d := by
  let N := 2*a + 1 + t
  have hx : 2*a+1+t ≤ N*N := Nat.le_mul_of_pos_left _ (by unfold N;omega)
  have hn : 64*(N*N) ≤ n := by rw [← Nat.mul_assoc];exact h.large
  omega

end
end MixedForest
