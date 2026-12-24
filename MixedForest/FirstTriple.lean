import MixedForest.OddReach

/-! # A first triple with even paths of total order at least ten -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem oddShortChoice (h : Trial c J N D) (hd : RestoreData N d q b η)
    (hbig : 6≤d) (hp : N=2*d+1) (hN : n≤N+3)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c) (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N)
    (hD : N+2*d ≤ D+4) :
    False := by
  obtain ⟨G,hG⟩ := selectBalanced c (d-1)
  have ha := h.oddSpokes hG.toBalanced (by omega) hp hD hN
  have hl : Level c G d :=
    ⟨h.trianglesAt hG.full (by omega) (by omega) ha,ha⟩
  have hm := h.highSize hG.full (by omega) hk hn hl
  have he : atLevel G d + atLevel G (d-1) ≤ 4 ∨ atLevel G d=0 := by
    by_cases hx : atLevel G d=0
    · exact .inr hx
    have hu := h.host
    have h₁ : d-1+1=d := by omega
    have h₂ := chargeTwo (d:=d-1) hG.full (by rw [h₁];exact hl) (by omega)
      (by omega) (by rw [h₁];omega)
    rw [h₁] at h₂
    have h₃ := Nat.mul_le_mul_right (atLevel G d) (show d-1-1≤d-1 by omega)
    left
    apply Nat.le_of_not_gt;intro hbad
    have h₄ := Nat.mul_le_mul_left (d-1-1) (show 5≤atLevel G d+atLevel G (d-1) by omega)
    rw [Nat.mul_add] at h₄
    omega
  obtain ⟨_,_,hh⟩ : ∃ S T, UpperChoice G N d S T := by
    rcases he with he|he
    · exact ⟨_,_,lowerBandHigh hG.toBalanced (by omega) hl hm (.inl he)⟩
    exact ⟨_,ordinaryChoice hm fun x hx => by have := hG.toBalanced.levelInternal hl hx;omega⟩
  obtain ⟨S,T,hu⟩ := hh.keep
  have hm := hu.large hG.full h hk hd
  have hd' := hd.range
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨B,hB,_⟩ := componentAt G hx
  have hl := hu.componentBound hB hd (h.noPath hG.full)
  obtain ⟨y,hy,hny⟩ := cardPos (S:=diffV S B) (by have := cardSubtract hB.1;omega)
  obtain ⟨C,hC,hy'⟩ := componentAt G hy
  obtain ⟨R,hR,hp⟩ := hu.joinPreferred hbig (by omega) (by omega) hG.full hB hC
    (separate hB hC hy' hny)
  exact h.noPath hR hp

theorem firstImpossible (hf : FirstData N d b η) (hbig : 4≤b) (hn : N≤n)
    (hk : directPrice N b η n ≤ UsesColors c)
    (hj : N = J.sum+3) (ha : ¬HasRainbowCopy c (3::J))
    (h₁ : antiRamsey (n-1) J+1 ≤ directPrice (N-3) (b-1) η (n-1))
    (h₃ : antiRamsey (n-3) J+1 ≤ directPrice (N-3) (b-1) η (n-3)) : False := by
  obtain ⟨D,ht,hK,hu,_,hD,hS,hW⟩ := firstTrial hf hn hk hj ha h₁ h₃
  have hd := hf.half
  have ho := hf.order
  -- Auxiliary index 3 is used only for the degree-band estimates.
  -- The coloring, forest and prices in the trial retain their original parameters.
  have hdata : RestoreData N d 3 (b-1) 1 := by constructor <;> omega
  by_cases h : N+2*d≤D+3
  · exact coreNoTriple (hW hbig h) ht hdata (by omega) hK hu
  have := hS (by omega)
  exact oddShortChoice ht hdata (by omega) (by omega) (by omega) hK hu hD

theorem firstMixed (hs : ∀ i∈J, 2≤i) (he : 1 ≤ evenCount J) : IsMixed (3::J) := by
  obtain ⟨j,hj,hj'⟩ := count_even_pos.mp he
  exact ⟨by intro i hi;rcases List.mem_cons.mp hi with rfl|hi;decide;exact hs i hi,
    ⟨3,by simp,by decide⟩,⟨j,by simp [hj],hj'⟩⟩

theorem firstParents (hs : ∀ i∈J, 2≤i) (ho : oddCount J=0) (h2 : 2 ∉ J)
    (hm : 3≤matchingBudget J) (hn : J.sum+3≤n) :
    FirstData (J.sum+3) (matchingBudget J+1) (matchingBudget J-1) (bonus J) ∧
    (antiRamsey (n-1) J+1 ≤ directPrice (J.sum+3-3) (matchingBudget J-1-1) (bonus J) (n-1)) ∧
    (antiRamsey (n-3) J+1 ≤ directPrice (J.sum+3-3) (matchingBudget J-1-1) (bonus J) (n-3)) := by
  have he := sum_eq_twice_budget_add_oddCount J
  have hF := budgetNoPair hs h2
  have ht := count_components J
  have hj : 0<J.length := List.length_pos_iff.mpr (by intro h;subst J;change 3≤0 at hm;omega)
  have h1 := evenParent hs ho h2 hm (n:=n-1) (by omega)
  have h3 := evenParent hs ho h2 hm (n:=n-3) (by omega)
  rw [Nat.add_sub_cancel,Nat.sub_sub,show 1+1=(2:Nat) from rfl]
  refine ⟨?_,Nat.le_of_eq h1,Nat.le_of_eq h3⟩
  unfold bonus;split <;> constructor <;> omega

theorem firstTripleLarge (hs : ∀ i∈J, 2≤i) (ho : oddCount J=0) (h2 : 2 ∉ J)
    (hm : 5≤matchingBudget J) (hn : J.sum+3≤n) :
    antiRamsey n (3::J) = mixedValue n (3::J) := by
  have ht := count_components J
  have hJ : 0<J.length := List.length_pos_iff.mpr (by intro h;subst J;change 5≤0 at hm;omega)
  have he := firstMixed hs (by omega)
  have h' : (3::J).sum=J.sum+3 := by simp [Nat.add_comm]
  have h0 := directPriceEq (F:=3::J) (n:=n) (by simp [h2]) h'
    (show matchingBudget (3::J)=matchingBudget J-1+2 by simp only [matchingBudget];omega)
    (show bonus J=bonus (3::J) by simp [bonus,evenCount])
  obtain ⟨hd,h1,h3⟩ := firstParents hs ho h2 (by omega) hn
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ he (by omega))
  intro c hc
  exact Nat.le_of_not_gt fun h => firstImpossible hd (by omega) hn (by rwa [←h0]) rfl hc h1 h3

end
end MixedForest
