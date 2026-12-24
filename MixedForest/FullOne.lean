import MixedForest.FoldNumbers

/-! # A component on all but the uncovered rows -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {s l E Z g₀ μ K₀ Y : Nat}
variable {P : WalkList n}

theorem fullTwoArithmetic (hs : 3 ≤ s) (hz : 2 ≤ Z) (ht : s ≤ 2*Z+1)
    (hl : g₀+1 ≤ s) (he : E+μ=chooseTwo (2*s))
    (hm : g₀*(2*s-1) ≤ 2*μ)
    (hy : 2*Y+(2+g₀) ≤ (2+g₀)*Z)
    (hk : K₀=splitValue (2*s+Z+2) (s-1)+2)
    (hd : K₀ ≤ E+Y+(2*s-1)) (hd' : K₀ ≤ E+Y+5+2*g₀) :
    μ+4 ≤ 2*s := by
  have h1 := twoPriceId (show 2 ≤ s by omega) (show 2*s+2 ≤ 2*s+Z by omega)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := congrArg ((s-1)*·) (show 2*Z+2-s+s=2*(Z+1) by omega)
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (s-1) 2] at h2
  have h3 := congrArg ((2+g₀)*·) (show Z-1+1=Z by omega)
  rw [Nat.mul_succ] at h3
  have h4 : 2*μ+2+(s-1)*(2*Z+2-s) ≤
      (2+g₀)*(Z-1) + min (2*(2*s-1)) (10+4*g₀) := by omega
  have hw : (2+g₀)*(Z-2) ≤ 2*(s-1)*(Z-2) := Nat.mul_le_mul_right _ (by omega)
  by_cases hu : s ≤ 4
  · have h5 := congrArg ((2+g₀)*·) (show Z-2+1=Z-1 by omega)
    have h6 := congrArg ((s-1)*·) (show 2*(Z-2)+(6-s)=2*Z+2-s by omega)
    rw [Nat.mul_succ] at h5
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (s-1) 2] at h6
    have h7 := show (s-1)*(6-s)=6 by
      rcases (show s=3 ∨ s=4 by omega) with h|h <;> rw [h] <;> decide
    have h8 := Nat.mul_le_mul_left g₀ (show 5 ≤ 2*s-1 by omega)
    by_cases h9 : s=3
    · omega
    have h10 := Nat.mul_le_mul_left g₀ (show 7 ≤ 2*s-1 by omega)
    omega
  have h5 := congrArg ((2+g₀)*·) (show (s-3)+(2*Z+1-s)=2*(Z-1) by omega)
  have h6 := congrArg ((s-1)*·) (show 2*Z+1-s+1=2*Z+2-s by omega)
  have h7 := Nat.mul_le_mul_right (2*Z+1-s) (show 2+g₀ ≤ 2*(s-1) by omega)
  rw [Nat.mul_add, Nat.mul_left_comm] at h5
  rw [Nat.mul_succ] at h6
  rw [Nat.mul_assoc] at h7
  have h8 : 4*μ ≤ 12+g₀*(s+5) := by
    have h9 := congrArg (g₀*·) (show s-3+3=s by omega)
    grind
  by_cases h9 : g₀ ≤ 1
  · have hh := Nat.mul_le_mul_right (s+5) h9
    omega
  have h10 := Nat.mul_le_mul_right (3*s-7) (show 2 ≤ g₀ by omega)
  have h11 := congrArg (g₀*·) (show 3*s-7+(s+5)=2*(2*s-1) by omega)
  rw [Nat.mul_add,Nat.mul_left_comm g₀ 2] at h11
  omega

theorem fullTwoPart (hr : Merged c R u v) (hs : 3 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : twoTarget s n ≤ UsesColors c) (hlate : UsesColors c < pairTarget s n)
    (h2 : 2 ∈ F) (hf : F.sum=2*s+3) (hno : ¬HasRainbowCopy c F)
    (hd : UsesColors c ≤ countIn R (free u v)+(2*s-1))
    (hp : longestCycle R (free u v) P) (hl : s+1 ≤ P.length)
    (hc : component R (free u v) B) (ha : inside (verts P) B)
    (hb : card B=2*s) : False := by
  have hm := free_card (adjNe hr.pair)
  have ⟨hE,hM⟩ := componentSplit hc
  let X := diffV (free u v) B
  let z := card X
  let μ := chooseTwo (2*s) - countIn R B
  let a := 2*s-P.length
  have hL : P.length ≤ 2*s := by
    rw [←hb,←cardList hp.1.2.1]; exact cardMono ha
  have he : countIn R B + μ = chooseTwo (2*s) := by
    have := countCap R B
    rw [hb] at this
    unfold μ;omega
  have hz : 2 ≤ z := by unfold z X;omega
  have hcost : a*(2*s-1) ≤ 2*μ := by
    have h1 := twiceChoose (2*s)
    have h2 := cycUpper hp hc.1 (by omega)
    rw [hb] at h2
    have h3 := congrArg (·*(2*s-1)) (show a+P.length=2*s by unfold a; omega)
    have h4 := congrArg (2*s*·) (show 2*s-1+1=2*s by omega)
    grind
  have hx : 2*countIn R X + (2+a) ≤ (2+a)*z := by
    have ht := componentExterior hr (by omega) hno hp.1 hc ha (by omega) (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hz)
    rw [show F.sum-1-P.length=2+a by unfold a;omega] at ht
    exact ht
  have hpc := meanPrice hr.toReserved (T:=X) (fun _ h => h.1) (diffClosed hc)
    (k:=2+a) (by change 2*countIn R X < (2+a)*z; omega) (by omega)
  change countIn R _ = countIn R B + countIn R X at hE
  obtain ⟨heq,ht⟩ := twoLate (by omega) hn hk hlate
  have hNe : 2*s+z+2=n := by unfold z X;omega
  rw [←hNe] at ht
  have heq' : UsesColors c=splitValue (2*s+z+2) (s-1)+2 := by rw [hNe];exact heq
  have hc' := fullTwoArithmetic hs hz (by omega) (show a+1 ≤ s by unfold a;omega)
    he hcost hx heq' (by omega) (by omega)
  have hk'' : chooseTwo (2*s)+2 ≤ UsesColors c := Nat.le_trans (Nat.le_max_left _ _) hk
  exact hno (oneBanFinish hr.full hr.pair h2
    (by omega) (by omega) (by rw [hb];omega) hc.1 (by omega) (by rw [hb];exact hk''))



end
end MixedForest
