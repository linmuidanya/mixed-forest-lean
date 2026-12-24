import MixedForest.DifferentSpoke

/-! # Restoring a triple while preserving the literal edge -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem Trial.pairContradiction (h : Trial c J N D) (h2 : 2∈J) (hn : N<n)
    (hd : 6 ≤ d) (hu : 2*d≤N) (hu' : N≤2*d+1)
    (hm : ∀ u, J.sum ≤ u → u ≤ n-1 → antiRamsey u J + n ≤ UsesColors c)
    (hp : 3*d+2 ≤ D) (hb : N+2*d≤D+3)
    (hk : chooseTwo J.sum+2 ≤ UsesColors c)
    (hw : chooseTwo J.sum+n+6 ≤ UsesColors c+2*J.sum) : False := by
  obtain ⟨G,hG⟩ := selectBalanced c (d-1)
  have hl := h.admissible hG.full hp hb
  have h₀ := h.order
  have hm' : (3::J).sum=N := by simp;omega
  apply h.avoid
  by_cases hi : J.sum ≤ card (upperRows G d)
  · obtain ⟨_,he⟩ := h.matching hG.full hl hi hm
    obtain ⟨_,hr⟩ := he.near hG.toBalanced hl (by omega)
    exact hr.edgeFinish (by rw [←lowerLevelSize G (by omega)];omega) hG.full
      (by simp [h2]) (by omega) (by omega) hd (by omega) (by rw [hm',h₀,Nat.add_sub_cancel];exact hk)
  let S := upperRows G d
  have hc := hl.spokes.edgeBound hG.full.1 hl.no (by omega)
  rw [repSize hG.full] at hc
  change UsesColors c ≤ countIn G S+(n-1) at hc
  change ¬J.sum ≤ card S at hi
  have hc' := countCap G S
  have hL := cardOutside S
  have hk' := nextChoose (J.sum-1)
  have hk'' := nextChoose (J.sum-2)
  rw [show J.sum-1+1=J.sum by omega] at hk'
  rw [show J.sum-2+1=J.sum-1 by omega] at hk''
  have he : card S=J.sum-1 := by
    by_cases hm : card S ≤ J.sum-2
    · have := chooseMonotone hm;omega
    omega
  rw [he] at hc'
  have hf : outside S=lowerRows G d := outsideOutside _
  have hno := Nat.le_trans (rainbowBound hG.full.1 (lowerRows G d)) hl.no.bound
  rw [←hf] at hno
  have hg := contactsAll G S
  rw [repSize hG.full] at hg
  apply smallHighSpokes (S:=S) (d:=d) hG.full h2 (by omega) (by omega) (by rw [he];omega)
    (by omega) (by omega) _ (by rw [he];omega)
  intro x hx
  exact Classical.byContradiction hx


end
end MixedForest
