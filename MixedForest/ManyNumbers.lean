import MixedForest.PairLoss

/-! # The two predecessor prices for several independent edges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


def twos (t : Nat) := List.replicate t 2

theorem twos_step (t : Nat) : twos (t+1)=2::twos t := List.replicate_succ

def batch (k t : Nat) := twos t ++ threes k

theorem batch_step (k t : Nat) : batch k (t+1)=2::batch k t := by
  rw [batch,twos_step,List.cons_append];rfl

theorem batch_counts (k t : Nat) :
    (batch k t).sum = 3*k+2*t ∧ matchingBudget (batch k t)=k+t ∧
    evenCount (batch k t)=t ∧ oddCount (batch k t)=k ∧
    (∀ j ∈ batch k t, j=2 ∨ j=3) := by
  induction t with
  | zero =>
    rw [show batch k 0=threes k from rfl,threesSum]
    have ho : oddCount (threes k)=k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [threes_step]
        simp [oddCount] at *
        omega
    have := threesCounts k
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨trivial,this.1,this.2.1,ho,fun _ h => Or.inr (this.2.2.1 _ h)⟩
  | succ t ih =>
    rw [batch_step]
    obtain ⟨ha,hb,hc,hd,he⟩ := ih
    simp only [List.sum_cons,ha,matchingBudget,hb,evenCount,hc,oddCount,hd,
      List.mem_cons] at *
    grind

theorem batch_mixed (hk : 1≤k) (ht : 1≤t) :
    IsMixed (batch k t) ∧ 2∈batch k t ∧ 3∈batch k t := by
  have h3 : 3∈batch k t := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [batch,threes_step]
  have h2 : 2∈batch k t := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    simp [batch_step]
  exact ⟨⟨fun j h => by have := (batch_counts k t).2.2.2.2 j h;omega,
    ⟨3,h3,by decide⟩,⟨2,h2,by decide⟩⟩,h2,h3⟩

def batchPrice (k t n : Nat) :=
  max (chooseTwo (3*k+2*t-3)+2) (splitValue n (k+t-2)+2+(if t=1 then 1 else 0))

theorem manyBase (hk : 1≤k) (ht : 2≤t) :
    chooseTwo (3*k+2*t-3) = splitValue (5*k+2*t-2) (k+t-2) + chooseTwo (t-2) := by
  have h1 := splitExact (b:=k+t-2) (n:=5*k+2*t-2) (by omega)
  have h2 := twiceChoose (3*k+2*t-3)
  have h3 := twiceChoose (k+t-2+1)
  have h4 := twiceChoose (t-2)
  have h5 : 3*k+2*t-3+3=3*k+2*t := by omega
  have h6 : k+t-2+2=k+t := by omega
  have h7 : 5*k+2*t-2+2=5*k+2*t := by omega
  have h8 : t-2+2=t := by omega
  grind

theorem batch_value (hk : 1≤k) (ht : 1≤t) (hn : 3*k+2*t≤n) :
    mixedValue n (batch k t)+1=batchPrice k t n := by
  obtain ⟨_,h2,h3⟩ := batch_mixed hk ht
  obtain ⟨ha,hb,hc,_⟩ := batch_counts k t
  by_cases he : n=(batch k t).sum
  · by_cases ht' : t=1
    · subst t;obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [show batch (j+1) 1=shortOrders (j+1) from rfl,shortValue (by omega)]
      rw [batchPrice,shortPrice,show j+1+1-2=j by omega,show 3*(j+1)+2*1-3=3*j+2 by omega]
      rfl
    subst n
    rw [mixedValue_spanning h2,ite_eq_left h3,ha,batchPrice,ite_eq_right ht']
    have hi : splitValue (3*k+2*t) (k+t-2) ≤ splitValue (5*k+2*t-2) (k+t-2) :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _
    have := manyBase hk (show 2≤t by omega)
    omega
  rw [mixedValue_general (.inr (by omega)),ha,hb,hc,batchPrice,
    show (batch k t).contains 2=true by simpa using h2,ite_eq_left rfl, Nat.sub_sub,show 2+1=(3:Nat) from rfl]
  omega

theorem batch_before (k t n : Nat) : batchPrice k t (n-1) ≤ batchPrice k t n := by
  have := Nat.mul_le_mul_left (k+t-2) (Nat.sub_le n 1)
  unfold batchPrice splitValue;omega

theorem batch_starter (h : 2≤k) (ht : 2≤t) (n : Nat) :
    batchPrice (k-1) (t+1) n ≤ batchPrice k t n := by
  have hh := chooseMonotone (show 3*(k-1)+2*(t+1)-3 ≤ 3*k+2*t-3 by omega)
  unfold batchPrice
  rw [show k-1+(t+1)-2=k+t-2 by omega];split <;> omega


theorem batch_diff (h : 2≤k) (ht : 2≤t) (hn : 3*k+2*t<n) :
    splitValue (n-2) (k+(t-1)-2)+n+(k+t-2) = splitValue n (k+t-2)+2 ∧
    chooseTwo (3*k+2*(t-1)-3)+2*(3*k+2*t) = chooseTwo (3*k+2*t-3)+9 := by
  have h1 := splitExact (b:=k+t-2) (n:=n) (by omega)
  have h2 := splitExact (b:=k+(t-1)-2) (n:=n-2) (by omega)
  have h3 := nextChoose (k+t-2)
  have h4 := twiceChoose (3*k+2*(t-1)-3)
  have h5 := twiceChoose (3*k+2*t-3)
  have h6 : k+(t-1)-2+1=k+t-2 := by omega
  have h7 : 3*k+2*(t-1)-3+2=3*k+2*t-3 := by omega
  have h8 : 3*k+2*t-3+3=3*k+2*t := by omega
  have h9 : n-2+2=n := by omega
  rw [h6] at h2
  grind

theorem batch_pair_drop (hk : 2≤k) (ht : 2≤t) (hn : 3*k+2*t<n) :
    batchPrice k (t-1) (n-2) + n + k + (if t=2 then 0 else 1) ≤ batchPrice k t n+3 := by
  have ⟨h1,h2⟩ := batch_diff hk ht hn
  have hb := manyBase (k:=k) (by omega) ht
  have he : chooseTwo (3*k+2*(t-1)-3)+n+k+(if t=2 then 0 else 1) ≤
      max (chooseTwo (3*k+2*t-3)) (splitValue n (k+t-2))+3 := by
    by_cases h : n ≤ 5*k+4*t-7
    · split <;> omega
    let u := 5*k+2*t-2
    have hu : u ≤ n := by unfold u;omega
    have hd : chooseTwo (t-2) ≤ (k+t-2-1)*(n-u) := by
      by_cases hl : t≤3
      · have := chooseMonotone (show t-2≤1 by omega)
        change _ ≤ 0 at this;omega
      have := Nat.mul_le_mul (show t-2 ≤ k+t-2-1 by omega) (show t-2-1≤n-u by unfold u;omega)
      unfold chooseTwo;omega
    have hn' := splitExact (b:=k+t-2) (n:=n) (by omega)
    have hu' := splitExact (b:=k+t-2) (n:=u) (by unfold u;omega)
    have hz : splitValue n (k+t-2)+u=splitValue u (k+t-2)+(k+t-2-1)*(n-u)+n := by
      have h3 : k+t-2-1+1=k+t-2 := by omega
      have h4 : n-u+u=n := by omega
      grind
    unfold u at *
    split <;> omega
  unfold batchPrice
  rw [ite_eq_right (show t≠1 by omega)]
  by_cases hh : t=2
  · rw [ite_eq_left hh,ite_eq_left (show t-1=1 by omega)] at *
    omega
  rw [ite_eq_right hh,ite_eq_right (show t-1≠1 by omega)] at *
  omega

theorem batch_first_drop (hk : 2≤k) (ht : 2≤t) (hn : n=3*k+2*t+1) :
    batchPrice k (t-1) (n-2)+n+(3*k-3) ≤ batchPrice k t n+3 := by
  have ⟨h1,h2⟩ := batch_diff hk ht (n:=n) (by omega)
  have hb := manyBase (k:=k) (by omega) ht
  have hh := splitExact (b:=k+t-2) (n:=n) (by omega)
  have hu := splitExact (b:=k+t-2) (n:=5*k+2*t-2) (by omega)
  have h3 : n+1 ≤ 5*k+2*t-2 := by omega
  have h4 := Nat.mul_le_mul_left (k+t-2) h3
  have h5 : (k+t-2)*n+(2*k-3)*k ≤ (k+t-2)*(5*k+2*t-2) := by
    have := Nat.mul_le_mul_left (2*k-3) (show k ≤ k+t-2 by omega)
    have h6 : n+(2*k-3)=5*k+2*t-2 := by omega
    rw [←h6,Nat.mul_add,Nat.mul_comm (k+t-2) (2*k-3)]
    omega
  have h6 := Nat.mul_le_mul_right k (show 1≤2*k-3 by omega)
  have h7 : 2*k-4 ≤ k*(2*k-3)-k := by
    have he := Nat.mul_le_mul_left (2*k-4) hk
    have : 2*k-4+1=2*k-3 := by omega
    rw [←this,Nat.mul_add,Nat.mul_one,Nat.mul_comm k]
    omega
  rw [Nat.mul_comm (2*k-3)] at h5 h6
  unfold batchPrice
  rw [ite_eq_right (show t≠1 by omega)]
  by_cases hh : t=2
  · rw [ite_eq_left (show t-1=1 by omega)]
    omega
  rw [ite_eq_right (show t-1≠1 by omega)]
  omega


theorem batch_center_drop (hk : 2≤k) (hn : 3*k+4<n) :
    batchPrice (k-1) 2 (n-4)+(n-1)+3*(k-1) ≤ batchPrice k 2 n := by
  have hA := twiceChoose (3*k+2*2-3)
  have hB := twiceChoose (3*(k-1)+2*2-3)
  have hK : k-1+1=k := by omega
  have hT : 3*(k-1)+2*2-3 +3=3*k+2*2-3 := by omega
  have hS : 3*k+2*2-3=3*k+1 := by omega
  have hC : chooseTwo (3*(k-1)+2*2-3)+9*k=chooseTwo (3*k+2*2-3)+3 := by grind
  have hB := splitExact (b:=k-1) (n:=n-4) (by omega)
  have hA' := splitExact (b:=k) (n:=n) (by omega)
  rw [hK] at hB
  have hch := nextChoose k
  have hn' : n-4+4=n := by omega
  have hL : splitValue (n-4) (k-1) + (n-1)+3*(k-1)=splitValue n k := by
    have hmul : k*n=(k-1)*(n-4)+4*(k-1)+n := by
      calc
        _ = (k-1+1)*n := by rw [hK]
        _ = (k-1)*n+n := by rw [Nat.add_mul,Nat.one_mul]
        _ = _ := by rw [Nat.mul_comm 4,←Nat.mul_add,hn']
    omega
  have hh : chooseTwo (3*k+2*2-3)+n≤splitValue n k+(6*k+1) ∨ n≤6*k+1 := by
    by_cases he : n≤6*k+1
    · exact .inr he
    left
    have h := manyBase (k:=k) (by omega) (t:=2) (by decide)
    rw [Nat.add_sub_cancel, show 2-2=(0:Nat) by decide,show chooseTwo 0=0 from rfl,Nat.add_zero] at h
    have ht := splitExact (b:=k) (n:=5*k+2*2-2) (by omega)
    have hm := Nat.mul_le_mul_right (n-(5*k+2*2-2)) (show 1≤k by omega)
    have hh := Nat.mul_le_mul_left k (show 5*k+2*2-2 ≤ n by omega)
    rw [Nat.one_mul] at hm
    have hq : k*n=k*(5*k+2*2-2)+k*(n-(5*k+2*2-2)) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le (show 5*k+2*2-2≤n by omega)]
    change chooseTwo (3*k+2*2-3)=_ at h
    omega
  unfold batchPrice
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,ite_eq_right (by decide : (2:Nat)≠1)]
  omega

end
end MixedForest
