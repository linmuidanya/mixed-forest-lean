import MixedForest.PairPart

/-!
# The four-vertex component in the P₅ ⊔ P₂ problem
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound

theorem pathFiveDense (hno : ¬hasPath G S 5)
    (he : card S < countIn G S) :
    ∃ B, component G S B ∧ card B = 4 ∧ 5 ≤ countIn G B := by
  generalize hm : card S = m
  induction m using Nat.strongRecOn generalizing S with
  | ind m ih =>
    have hcap := countCap G S
    have hs : 0 < card S := by
      by_cases h : card S=0
      · rw [emptyCount _ h,h] at he
        omega
      omega
    obtain ⟨x,hx⟩ := cardPos hs
    obtain ⟨B,hb,hy⟩ := componentAt G hx
    obtain ⟨hc,hd⟩ := componentSplit hb
    by_cases ha : card B < countIn G B
    · have hh : card B ≤ 4 := by
        apply Nat.le_of_not_gt
        intro hz
        have hle := connectedPathBound hb.2.1 (p:=4) (by decide) hz
          (fun ⟨P,hp,hl⟩ => hno ⟨P,pathWiden hp hb.1,hl⟩)
        have heq := kopylovExpand (N:=card B) (k:=4) (z:=1) (by omega) (by decide)
        change countIn G B ≤ max (h (card B) 4 1) (h (card B) 4 1) at hle
        omega
      have ht := countCap G B
      have hq := twiceChoose (card B)
      have hh' : card B = 4 := by
        by_cases h0 : 3 < card B
        · omega
        have := Nat.mul_le_mul_right (card B) (Nat.le_of_not_gt h0)
        omega
      exact ⟨B,hb,hh',by omega⟩
    have hh : 0 < card B := List.length_pos_of_mem (vertexMem.mpr hy)
    obtain ⟨A,hA,hv,hE⟩ := ih (card (diffV S B)) (by omega) (S:=diffV S B)
      (fun ⟨P,hp,hl⟩ => hno ⟨P,pathWiden hp (fun _ h => h.1),hl⟩) (by omega) rfl
    refine ⟨A,⟨fun i h => (hA.1 i h).1,hA.2.1,?_⟩,hv,hE⟩
    intro i j hi hj ha
    exact hA.2.2 i j hi (diffClosed hb i j (hA.1 i hi) (hA.1 i hi).1 hj ha) ha

theorem fivePair (hn : 8 ≤ n) (hk : pairTarget 2 n ≤ UsesColors c) :
    HasRainbowCopy c [5,2] := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  have hm := free_card (adjNe hr.pair)
  obtain ⟨hl,_,hpath⟩ := residualLower (by decide : 2 ≤ 2) hn hk hno hr.toReserved
  change splitValue _ 1 + 2 ≤ _ at hl
  have he := splitExact (n:=card (free u v)) (b:=1) (by omega)
  change splitValue _ 1 + 1 = 1 * _ at he
  obtain ⟨B,hc,hb,hE⟩ := pathFiveDense hpath (by omega)
  obtain ⟨hE',hM⟩ := componentSplit hc
  have hcap := countCap R B
  rw [hb] at hcap
  have c4 : chooseTwo 4 = 6 := by decide
  obtain ⟨P,hp,hq⟩ := denseHamilton (G:=R) (S:=B) (by omega)
    (by unfold missing; rw [hb];omega)
  have hp' : cycleOn R (free u v) P :=
    ⟨hp.1,hp.2.1,fun _ h => hc.1 _ (hp.2.2.1 _ h),hp.2.2.2⟩
  rw [hb] at hq
  have hx := componentExterior hr (by decide) hno hp' hc hp.2.2.1
    (by rw [hq];decide) (by omega)
  rw [hq] at hx
  change 2*_+2 ≤ 2*_ at hx
  have hk' : chooseTwo 4+2 ≤ UsesColors c := Nat.le_trans (Nat.le_max_left _ _) hk
  exact hno (oneBanFinish hr.full hr.pair (by decide)
    (by omega) (by rw [hb];decide) (by rw [hb];omega)
    hc.1 (by omega) (by rw [hb];exact hk'))

end
end MixedForest
