import MixedForest.ConnectedBand

/-! # A transfer at the lower degree level -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

theorem reducedRestoreAt (hj : IsMixed J) (h2 : 2∈J)
    (hh : ∀ u, J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : J.sum+3<n) (hb : matchingBudget J=b+1) (hb' : 2≤b)
    (hk : 2*b ≤ J.sum) (hd : 8≤d) (hh₁ : 2*d≤4*b) (hn₁ : J.sum+6≤n) (hn₂ : n≤J.sum+10) (hu : 2*d≤J.sum+3) (hu' : J.sum+3≤2*d+1)
    (hW : chooseTwo J.sum+n+6 ≤ mixedValue n (3::J)+1+2*J.sum)
    (hB : splitValue n b+2+bonus J+(J.sum+2*(d-1)) ≤ mixedValue n (3::J)+1+(n+2*b-3))
    (hX : chooseTwo J.sum+n+2*d+4 ≤ mixedValue n (3::J)+1+3*J.sum) :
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
  have ht : Trial c J (J.sum+3) (J.sum+2*(d-1)) := by
    refine ⟨rfl,by omega,ha,hm _ (by omega) (by omega),?_⟩
    rw [hh _ (by omega) (by omega)]
    have := otherValueCost (n:=n-3) h2 hb (by omega)
    omega
  apply ht.reducedContradiction h2 hn hd hu hu' hm (by omega) (by omega) _ _ hn₁ hn₂ hc (by omega)
  · intro u hm hu
    rw [hh _ hm (by omega)]
    by_cases hs : u=J.sum
    · rw [hs,mixedValue_spanning h2]
      split <;> omega
    have hx := otherValueCost (n:=u) h2 hb (by omega)
    have hy := splitAdvance (m:=u) (n:=n-1) (b:=b-1) (by omega) (by omega)
    have hz := Nat.mul_le_mul_left (b-1) (show 3≤n-1-u by omega)
    omega
  intro u hm hu
  rw [hh _ hm (by omega)]
  by_cases hs : u=J.sum
  · rw [hs,mixedValue_spanning h2]
    split <;> omega
  have hx := otherValueCost (n:=u) h2 hb (by omega)
  have hy := splitAdvance (m:=u) (n:=n-1) (b:=b-1) (by omega) (by omega)
  have hz := Nat.mul_le_mul_left (b-1) (show 4≤n-1-u by omega)
  omega



theorem gapToLinear (_hb : 2*b≤k) (hk : k=2*b+q+1) (v : Nat) :
    2*splitValue (k+v) b + b*b + b*(2*q+1) + q*(q+1) =
      2*chooseTwo k + 2*b*v := by
  have h₁ := twiceChoose k
  have h₂ := twiceChoose (b+1)
  have h₃ := splitExact (b:=b) (n:=k+v) (by omega)
  grind

theorem reducedHorizon (hk : k=2*b+q+1)
    (hd : 2*d≤k+3) (hu : k+3≤2*d+1) (he : η≤1)
    (ha : q=2 ∧ 7≤b ∨ q=3 ∧ 5≤b ∨ q=4 ∧ 4≤b) :
    splitValue (k+2*(d-1)-2*b+2) b + 1 + η ≤ chooseTwo k ∧
    splitValue (k+5) b + 2*d + η ≤ chooseTwo k+2*b+2 := by
  have h₁ := gapToLinear (by omega) hk (2*d-2*b)
  have h₂ := gapToLinear (by omega) hk 5
  rw [show k+2*(d-1)-2*b+2=k+(2*d-2*b) by omega]
  rcases ha with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  · have := Nat.mul_le_mul_left b hb
    rw [show 2*d-2*b=6 by omega] at h₁ ⊢;omega
  · have := Nat.mul_le_mul_left b hb
    rw [show 2*d-2*b=6 by omega] at h₁ ⊢;omega
  have hsq : 7*b≤b*b+12 := by
    have hm := Nat.mul_le_mul_left (b-4) (show 3≤b by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at hm
    have := Nat.mul_le_mul_right b hb
    omega
  rw [show 2*d-2*b=8 by omega] at h₁ ⊢;omega

theorem reducedCeiling (hk : k=2*b+q+1)
    (hd : 2*d≤k+3) (_hn : k+4≤n)
    (ha : q=2 ∧ 7≤b ∨ q=3 ∧ 5≤b ∨ q=4 ∧ 4≤b) (hh : q=b → η=1)
    (hc : chooseTwo k+2≤K₀) (hl : splitValue n b+2+η≤K₀) :
    chooseTwo k+n+7 ≤ K₀+2*k ∧ chooseTwo k+n+2*d+4≤K₀+3*k := by
  by_cases hh' : n≤2*k-5
  · omega
  have hh' : 2*k-4≤n := by omega
  have hx := splitAdvance (b:=b) (m:=2*k-4) (n:=n) (by omega) hh'
  have hm := Nat.le_mul_of_pos_left (n-(2*k-4)) (show 1≤b by omega)
  have hy := gapToLinear (by omega) hk (k-4)
  rw [show k+(k-4)=2*k-4 by omega] at hy
  have hz : chooseTwo k + 1 ≤ splitValue (2*k-4) b+η := by
    have hx' : b≤k-4 := by omega
    have hx'' : 2*b*(k-4)+6*b=4*(b*b)+2*b*q := by
      have h : k-4+4=k := by omega
      grind
    rcases ha with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
    · have := Nat.mul_le_mul_left b hb;omega
    · have := Nat.mul_le_mul_left b hb;omega
    by_cases hh' : b=4
    · subst b;omega
    have := Nat.mul_le_mul_left b (show 5≤b by omega)
    omega
  omega


end
end MixedForest
