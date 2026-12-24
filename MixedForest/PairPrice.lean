import MixedForest.EdgeTrial

/-! # Exact integer prices for the edge-preserving triple reduction -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem splitAdvance {m n b : Nat} (hb : b≤m) (hm : m≤n) :
    splitValue n b = splitValue m b + b*(n-m) := by
  have h₁ := splitExact hb
  have h₂ := splitExact (Nat.le_trans hb hm)
  have := Nat.mul_le_mul_left b hm
  rw [Nat.mul_sub];omega

theorem pairValueCost (h2 : 2∈J) (hb : matchingBudget J=b+1)
    (hc : mixedValue n (3::J) +1≤K₀) (hu : J.sum+3<n) :
    chooseTwo J.sum+2 ≤ K₀ ∧ splitValue n b+2+bonus J ≤ K₀ := by
  have hs : (3::J).sum=J.sum+3 := by simp [Nat.add_comm]
  rw [mixedValue_general (.inr (by omega : (3::J).sum<n)),hs] at hc
  simp [matchingBudget,evenCount,h2,hb,show 1+(b+1)-2=b by omega] at hc
  unfold bonus;omega

theorem otherValueCost (h2 : 2∈J) (hb : matchingBudget J=b+1) (hn : J.sum<n) :
    mixedValue n J ≤ max (chooseTwo (J.sum-3)+1) (splitValue n (b-1)+1+bonus J) := by
  rw [mixedValue_general (.inr hn),hb]
  simp [h2,bonus,Nat.sub_sub]

theorem centerBudget (hb : 1≤b) (hn : b≤k) (hkn : 4≤k)
    (hhi : chooseTwo k ≤ splitValue (2*k-4) b + η)
    (hc : chooseTwo k+2≤K₀) (hl : splitValue n b+2+η≤K₀) :
    chooseTwo k+n+6 ≤ K₀+2*k := by
  by_cases hh : n≤2*k-4
  · omega
  have hx := splitAdvance (b:=b) (m:=2*k-4) (n:=n) (by omega) (by omega)
  have := Nat.le_mul_of_pos_left (n-(2*k-4)) hb
  omega

theorem tripleBudget (hb : 1≤b) (hk : 2*b ≤ k) (hkn : k+4≤n)
    (hlo : splitValue (k+2*d-2*b+2) b + 1 + η ≤ chooseTwo k)
    (hc : chooseTwo k+2 ≤ K₀) (hl : splitValue n b+2+η≤K₀) :
    splitValue n b+2+η+(k+2*d) ≤ K₀+(n+2*b-3) := by
  by_cases hh : k+2*d-2*b+2<n
  · omega
  have hx := splitAdvance (b:=b) (m:=n) (n:=k+2*d-2*b+2) (by omega) (by omega)
  have := Nat.le_mul_of_pos_left (k+2*d-2*b+2-n) hb
  omega

theorem cliqueDropThree (hk : 3≤k) :
    chooseTwo k = chooseTwo (k-3) + (3*k-6) := by
  have h1 := nextChoose (k-1)
  have h2 := nextChoose (k-2)
  have h3 := nextChoose (k-3)
  rw [show k-1+1=k by omega] at h1
  rw [show k-2+1=k-1 by omega] at h2
  rw [show k-3+1=k-2 by omega] at h3
  omega


theorem pairRestoreAt (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : J.sum+3<n) (hb : matchingBudget J=b+1) (hb' : 2≤b)
    (hk : 2*b ≤ J.sum) (hd : 6≤d) (hu : 2*d≤J.sum+3) (hu' : J.sum+3≤2*d+1)
    (hW : chooseTwo J.sum+n+6 ≤ mixedValue n (3::J)+1+2*J.sum)
    (hB : splitValue n b+2+bonus J+(J.sum+2*d) ≤ mixedValue n (3::J)+1+(n+2*b-3)) :
    antiRamsey n (3::J)=mixedValue n (3::J) := by
  have h₀ : (3::J).sum=J.sum+3 := by simp [Nat.add_comm]
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ (prependTriple hj) (by omega))
  intro c ha
  apply Nat.le_of_not_gt;intro hK
  have ⟨hc,hl⟩ := pairValueCost h2 hb hK hn
  have hp := cliqueDropThree (k:=J.sum) (by omega)
  obtain ⟨h₁,h₃⟩ := splitFirstDel (n:=n) hb' (by omega)
  have hm : ∀ u, J.sum ≤ u → u ≤ n-1 → antiRamsey u J + n ≤ UsesColors c := by
    intro u hj' hu
    rw [hh _ hj' (by omega)]
    by_cases hs : u=J.sum
    · rw [hs,mixedValue_spanning h2]
      split <;> omega
    have hx := otherValueCost (n:=u) h2 hb (by omega)
    have hy := splitAdvance (m:=u) (n:=n-1) (b:=b-1) (by omega) hu
    omega
  have ht : Trial c J (J.sum+3) (J.sum+2*d) := by
    refine ⟨rfl,by omega,ha,hm _ (by omega) (by omega),?_⟩
    rw [hh _ (by omega) (by omega)]
    have := otherValueCost (n:=n-3) h2 hb (by omega)
    omega
  exact ht.pairContradiction h2 hn hd hu hu' hm (by omega) (by omega) hc (by omega)

theorem pairRestoreBound (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : J.sum+3<n) (hb : matchingBudget J=b+1) (hb' : 2≤b)
    (hk : 2*b ≤ J.sum) (hd : 6≤d) (hu : 2*d≤J.sum+3) (hu' : J.sum+3≤2*d+1)
    (hhi : chooseTwo J.sum ≤ splitValue (2*J.sum-4) b + bonus J)
    (hlo : splitValue (J.sum+2*d-2*b+2) b + 1 + bonus J ≤ chooseTwo J.sum) :
    antiRamsey n (3::J)=mixedValue n (3::J) := by
  have ⟨hc,hl⟩ := pairValueCost (K₀:=mixedValue n (3::J)+1) h2 hb (Nat.le_refl _) hn
  exact pairRestoreAt hj h2 hh hn hb hb' hk hd hu hu'
    (centerBudget (by omega) (by omega) (by omega) hhi hc hl)
    (tripleBudget (by omega) hk hn hlo hc hl)


theorem pairBounds {k : Nat} (hk : k=2*b+q+1)
    (hd : 2*d≤k+3) (hu : k+3≤2*d+1)
    (hb : q≤b) (hq : 2≤q) (he : η≤1)
    (ha : 5≤q ∨ 11≤b ∨ q=3 ∧ 8≤b ∨ q=4 ∧ 10≤b) :
    chooseTwo k ≤ splitValue (2*k-4) b + η ∧
    splitValue (k+2*d-2*b+2) b + 1 + η ≤ chooseTwo k := by
  have hb' : 5≤b := by omega
  have h₁ := twiceChoose k
  have h₂ := twiceChoose (b+1)
  have h₃ := splitExact (b:=b) (n:=2*k-4) (by omega)
  have h₄ := splitExact (b:=b) (n:=k+2*d-2*b+2) (by omega)
  have h₅ : 2*(splitValue (2*k-4) b)+7*b+q*(q+1) = 2*chooseTwo k+3*b*b := by
    have hm : 2*k-4+4=2*k := by omega
    grind
  constructor
  · have := Nat.mul_le_mul hb (Nat.succ_le_succ hb)
    have := Nat.mul_le_mul_right b hb'
    grind
  have ht : 2*chooseTwo k + 2*b*(2*d-2*b+2) =
      2*splitValue (k+2*d-2*b+2) b + b*b+2*b*q+b+q*(q+1) := by
    rw [show k+2*d-2*b+2=k+(2*d-2*b+2) by omega] at h₄ ⊢
    grind
  by_cases h : 5≤q
  · have hle := Nat.mul_le_mul_left (2*b) (show 2*d-2*b+2≤2*q by omega)
    have hs := Nat.mul_le_mul_left (b-q) (show q≤b from hb)
    have h₆ : 2*b*q ≤ b*b+q*q := by
      have h₇ := Nat.mul_le_mul_right q hb
      have h₈ := Nat.mul_le_mul_right b hb
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm q b] at hs
      rw [Nat.mul_comm q b] at h₈
      rw [Nat.mul_assoc, Nat.two_mul]
      omega
    grind
  have ht₁ := Nat.mul_le_mul_left b (show (if q=2 then 11 else if q=3 then 8 else 10)≤b by split <;> (try split) <;> omega)
  have hq' : q=2 ∨ q=3 ∨ q=4 := by omega
  rcases hq' with rfl|rfl|rfl
  · have : 2*d-2*b+2=8 := by omega
    simp at ht₁;rw [this] at ht;grind
  · have : 2*d-2*b+2=8 := by omega
    simp at ht₁;rw [this] at ht
    by_cases h8 : b=8
    · subst b;omega
    have := Nat.mul_le_mul_left b (by omega : 9≤b)
    grind
  have : 2*d-2*b+2=10 := by omega
  simp at ht₁;rw [this] at ht
  by_cases h10 : b=10
  · subst b;omega
  have := Nat.mul_le_mul_left b (by omega : 11≤b)
  grind

end
end MixedForest
