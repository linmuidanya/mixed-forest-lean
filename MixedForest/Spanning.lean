import MixedForest.OutsideThree

/-! # Spanning hosts with an actual edge component
The numerical index is separated from the graph extraction. -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}


/-- Twice the cone price comparison, without truncated subtractions. -/
theorem indexIneq {i r a : Nat} (hi : 1 ≤ i) (hm : m = 2*i + r)
    (hb : chooseTwo (m-1) + 2 + a ≤ chooseTwo (m-i) + i*(i-1) + 2*i + 1) :
    i*i + 4 + 2*a + 2*(i-1)*r ≤ 7*i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show m-1 = 1+2*j+r by omega,show m-(1+j) = 1+j+r by omega,
    show 1+j-1 = j by omega] at hb
  rw [show 1+j-1 = j by omega]
  have h1 := twiceChoose (1+2*j+r)
  have h2 := twiceChoose (1+j+r)
  grind

/-- Above the small central indices, only an isolated vertex can remain. -/
theorem indexLarge {i r a : Nat} (hi : 1 ≤ i) (hm : 13 ≤ 2*i+r)
    (hc : i*i + 4 + 2*a + 2*(i-1)*r ≤ 7*i) : i = 1 := by
  have h : i < 7 := by
    apply Nat.lt_of_not_ge
    intro h'
    have := Nat.mul_le_mul_right i (show 7 ≤ i by omega)
    omega
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (simp at hc; omega)

theorem isolatedFinish (h : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (hs : n = F.sum) (hl : 9 ≤ n)
    (hK : chooseTwo (n-3) + 2 + spanExtra F ≤ UsesColors c)
    (hx : free u v x) (hd : degreeIn R (free u v) x = 0) :
    HasRainbowCopy c F := by
  have hc := free_card (adjNe h.pair)
  have ht := removeOneCard hx
  let S := without (free u v) x
  have hS : card S = n - 3 := by unfold S;omega
  have ho : OutsideThree S u v x := by
    refine ⟨adjNe h.pair,hx.2.symm,hx.1,?_⟩
    intro y
    unfold S without free
    grind
  have hP := h.price trivial hx
  rw [hd,eraseCount R (free u v) x,hd] at hP
  apply threeOutsideFinish h.full h2 (by rw [hS];omega) (by rw [hS];omega) ho
  · rw [hS]; unfold S;omega
  rwa [hS]

theorem spanningObstruction (h : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (hs : n = F.sum) (hl : 9 ≤ n)
    (hK : chooseTwo (n-3) + 2 + spanExtra F ≤ UsesColors c)
    (hno : ¬HasRainbowCopy c F) :
    ∃ i r x, free u v x ∧ 2 ≤ i ∧ n = 2*i+r+2 ∧
      degreeIn R (free u v) x + 1 ≤ i ∧
      countIn R (free u v) ≤ chooseTwo (i+r) + i*(i-1) ∧
      i*i + 4 + 2*spanExtra F + 2*(i-1)*r ≤ 7*i := by
  have hc := free_card (adjNe h.pair)
  have hnp : ¬hasPath R (free u v) (card (free u v)) :=
    fun ht => hno (pathAndPair h.full h.pair h2 ht (hc.trans hs))
  obtain ⟨i,x,hx,hi,hm,hd,he⟩ := pathIndex (by omega) hnp
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  have hi' : 2 ≤ i := by
    apply Nat.le_of_not_gt
    intro hb
    exact hno (isolatedFinish h h2 hs hl hK hx (by omega))
  refine ⟨i,r,x,hx,hi',by omega,hd,?_,?_⟩
  · rwa [show i + r = card (free u v) - i by omega]
  apply indexIneq hi hr
  rw [show card (free u v) - 1 = n - 3 by omega]
  have hp := h.price trivial hx
  omega

theorem spanningLarge (h : IsMixed F) (h2 : 2 ∈ F) (hl : 15 ≤ F.sum) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  rw [mixedValue_spanning h2]
  apply arBound.mpr
  intro d hno
  change UsesColors d ≤ chooseTwo (F.sum-3) + 1 + spanExtra F
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨R,u,v,hr⟩ := getReserve d (by omega)
  obtain ⟨i,r,x,_,hi,hs,_,_,hc⟩ := spanningObstruction hr h2 rfl (by omega) (by omega) hno
  have := indexLarge (by omega) (by omega) hc
  omega

end
end MixedForest
