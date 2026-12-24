import MixedForest.OneBan

/-!
# One odd component, one edge

The only graph-structure inputs are optimal reserve exchanges, the
Erdős--Gallai cycle bound and the projected Kopylov core.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {s j : Nat} {B A : VSet n} {P : WalkList n}

theorem componentExterior (hr : Merged c R u v) (hF : 0 < F.sum)
    (hf : ¬HasRainbowCopy c F) (hp : cycleOn R (free u v) P)
    (hc : component R (free u v) B) (hs : inside (verts P) B)
    (hk : P.length+3 ≤ F.sum) (hz : 0 < card (diffV (free u v) B)) :
    2*countIn R (diffV (free u v) B) + (F.sum-1-P.length) ≤
    (F.sum-1-P.length) * card (diffV (free u v) B) := by
  apply egCycleBound (by omega) hz
  intro Q hq
  have hq' : cycleOn R (free u v) Q :=
    ⟨hq.1,hq.2.1,fun i h => (hq.2.2.1 i h).1,hq.2.2.2⟩
  have ht := sumCycles hr hf hF hp hq' (compClosed hc) hs (fun i h => (hq.2.2.1 i h).2)
  omega

theorem emptyCount (G : Graph n) (hz : card S = 0) : countIn G S = 0 := by
  have := countCap G S
  rw [hz] at this
  exact Nat.eq_zero_of_le_zero this

theorem meanPrice (hr : Reserved c R u v (allV n)) (hs : inside T (free u v))
    (hc : sealedSet R (free u v) T)
    (h : 2*countIn R T < k*card T) (_hk : 0 < k) :
    UsesColors c ≤ countIn R (free u v) + 2*k+1 := by
  obtain ⟨x,hx,hd⟩ := getCheap h
  have ht := hr.price trivial (hs _ hx)
  rw [restrictDegree hs hc hx] at ht
  omega

theorem cycUpper (hp : longestCycle G S P)
    (hs : inside A S) (ht : 0 < card A) :
    2*countIn G A ≤ P.length*(card A-1) := by
  have hc := egCycleBound (Nat.le_trans (by decide : 2 ≤ 3) hp.1.1) ht (fun Q hq => hp.2 Q
    ⟨hq.1,hq.2.1,fun i h => hs _ (hq.2.2.1 i h),hq.2.2.2⟩)
  have h := congrArg (P.length*·) (show card A-1+1=card A by omega)
  rw [Nat.mul_succ] at h
  omega

theorem peeledAverage {r v₀ s j E : Nat} (hj : 1 ≤ j) (hr : r+j=2*s)
    (hr' : s+1 ≤ r) (hv : r ≤ v₀) (he : E ≤ chooseTwo r + j*(v₀-r)) :
    E ≤ (s-1)*v₀ := by
  have h1 := twiceChoose r
  have h2 := Nat.mul_le_mul_right r (show r ≤ 2*(s-1)+1 by omega)
  have h3 := Nat.mul_le_mul_right (v₀-r) (show j ≤ s-1 by omega)
  have h4 := congrArg ((s-1)*·) (show v₀-r+r=v₀ by omega)
  grind

theorem priceSmallIndex (hr : Reserved c R u v (allV n))
    (hc : component R (free u v) B) (ha : inside A B)
    (hpeel : peels R B A 1) (hv : card A < card B) :
    UsesColors c ≤ countIn R (free u v) + 5 := by
  obtain ⟨x,hx,_,hd⟩ := hpeel B ha (fun i h => h) hv
  have ht := hr.price trivial (hc.1 x hx)
  rw [restrictDegree hc.1 (compClosed hc) hx] at ht
  omega

/-- A component of order exactly 2s must be nearly complete. -/
theorem fullPart (hr : Merged c R u v) (hs : 3 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c)
    (hno : ¬HasRainbowCopy c [2*s+1,2])
    (hp : longestCycle R (free u v) P) (hl : s+2 ≤ P.length)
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
  have hore : 0 < a → 2*s-2 ≤ μ := by
    intro h
    apply Nat.le_of_not_gt
    intro hm'
    obtain ⟨Q,hq,hq'⟩ := denseHamilton (G:=R) (S:=B) (by omega)
      (by unfold missing; rw [hb]; change μ ≤ _;omega)
    have hl' := hp.2 Q ⟨hq.1,hq.2.1,fun _ h => hc.1 _ (hq.2.2.1 _ h),hq.2.2.2⟩
    unfold a at h;omega
  have hx : 2*countIn R X + (2+a) ≤ (2+a)*z := by
    have ht := componentExterior hr (by simp) hno hp.1 hc ha (by simp;omega) (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hz)
    rw [show [2*s+1,2].sum-1-P.length=2+a by simp;unfold a;omega] at ht
    exact ht
  have hpc := meanPrice hr.toReserved (T:=X) (fun _ h => h.1) (diffClosed hc)
    (k:=2+a) (by change 2*countIn R X < (2+a)*z; omega) (by omega)
  have hd := pairPrice (by omega) hn hk hno hr.toReserved
  change countIn R _ = countIn R B + countIn R X at hE
  have hk' : pairTarget s (2*s+z+2) ≤ UsesColors c := by
    rw [show 2*s+z+2=n by unfold z X;omega]
    exact hk
  have hc' := fullIndex hs hz (show a+2 ≤ s by unfold a;omega) he hcost hore hx hk'
    (by omega) (by omega)
  have hk'' : chooseTwo (2*s)+2 ≤ UsesColors c := Nat.le_trans (Nat.le_max_left _ _) hk
  exact hno (oneBanFinish hr.full hr.pair (by simp)
    (by omega) (by rw [hb]; simp) (by rw [hb];omega) hc.1 (by omega) (by rw [hb];exact hk''))


theorem peeledPart (hr : Merged c R u v) (hs : 3 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c)
    (hno : ¬HasRainbowCopy c [2*s+1,2])
    (hp : longestCycle R (free u v) P) (hl : s+2 ≤ P.length) (hL : P.length ≤ 2*s)
    (hc : component R (free u v) B)
    (hx : 0 < card (diffV (free u v) B) →
      2*countIn R (diffV (free u v) B) + (2*s+2-P.length) ≤
        (2*s+2-P.length) * card (diffV (free u v) B))
    (ha : inside A B) (hj : 1 ≤ j) (hj' : j ≤ s-1)
    (he : card A+j=2*s) (hpeel : peels R B A j) : False := by
  have hm := free_card (adjNe hr.pair)
  have ⟨hE,hM⟩ := componentSplit hc
  have hble := cardMono ha
  have hb := countCap R A
  have hg := peelCount ha hpeel
  have hmain := peeledAverage (s:=s) hj he (by omega) hble (Nat.le_trans hg (Nat.add_le_add_right hb _))
  have hK := pairPrice (by omega) hn hk hno hr.toReserved
  have hl' := (residualLower (by omega) hn hk hno hr.toReserved).1
  have hz := shortRows hs hl (by omega) hM.symm hmain hx (hE ▸ hl')
  have h0 := cycUpper hp (A:=A) (fun i h => hc.1 i (ha i h)) (by omega)
  have hk' : pairTarget s (card (free u v)+2) ≤ UsesColors c := by rw [hm]; exact hk
  by_cases ht : 2 ≤ j
  · have hX : 2*countIn R (diffV (free u v) B) ≤ (2*s+2-P.length)*card (diffV (free u v) B) := by
      by_cases hz' : card (diffV (free u v) B)=0
      · rw [emptyCount _ hz']; omega
      have := hx (by omega)
      omega
    have hA := higherIndexCap hs ht he (by omega) hL hb h0 hz hX
    have hB := higherIndex hs ht he (by omega) (by omega) hk'
    rw [show card (free u v)-card A=card B-card A+card (diffV (free u v) B) by omega, Nat.mul_add] at hB
    omega
  have hj1 : j=1 := by omega
  subst j
  rw [Nat.one_mul] at hg
  apply firstIndex hs he hL (by omega) hM.symm hble hb h0 hz hx (emptyCount R) hk'
  · omega
  · intro hv
    have := priceSmallIndex hr.toReserved hc ha hpeel hv
    omega
  intro hz'
  have haveh : 2*countIn R (diffV (free u v) B) <
      (2*s+2-P.length)*card (diffV (free u v) B) := by have := hx hz';omega
  have hp' := meanPrice hr.toReserved (fun _ h => h.1) (diffClosed hc) haveh (by omega)
  omega

theorem solePairLarge (hs : 3 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c) :
    HasRainbowCopy c [2*s+1,2] := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  have hm := free_card (adjNe hr.pair)
  obtain ⟨hl,_,hpath⟩ := residualLower (by omega) hn hk hno hr.toReserved
  obtain ⟨P,hp,hL⟩ := cycleMax (by omega) (by omega) (pairRows hs (by omega) hl)
  have hlen : P.length ≤ 2*s :=
    Nat.le_of_not_gt (fun h => hpath (pathLengthDown (dcOpen hp.1).1 (by omega) h))
  obtain ⟨B,hc,ha,hb⟩ := cycleComponent hp.1
  by_cases hv : card B=2*s
  · exact fullPart hr hs hn hk hno hp hL hc ha hv
  have hout := componentExterior hr (by simp) hno hp.1 hc ha (by simp;omega)
  rw [show [2*s+1,2].sum-1-P.length=2*s+2-P.length by simp <;> omega] at hout
  by_cases hsmall : card B < 2*s
  · apply peeledPart hr hs hn hk hno hp hL hlen hc hout
      (A:=B) (j:=2*s-card B) (fun _ h => h) (by omega) (by omega) (by omega)
    intro U _ hu hgt
    exact (Nat.not_lt_of_ge (cardMono hu) hgt).elim
  have havoid : ¬hasPath R B (2*s+1) := by
    rintro ⟨Q,hq,hlen⟩
    exact hpath ⟨Q,pathWiden hq hc.1,hlen⟩
  rcases componentCore hc.2.1 (by omega) (by omega) havoid with hcore|⟨A,j,hi,hj,hj',had,hp'⟩
  · rw [show (2*s-1)/2=s-1 by omega] at hcore
    obtain ⟨hE,hM⟩ := componentSplit hc
    rw [hE,hM,splitRowsAdd (by omega)] at hl
    by_cases hz : card (diffV (free u v) B)=0
    · rw [hz,Nat.mul_zero,emptyCount _ hz] at hl
      omega
    have h1 := hout (by omega)
    have h2 := Nat.mul_le_mul_right (card (diffV (free u v) B))
      (show 2*s+2-P.length ≤ 2*(s-1) by omega)
    rw [Nat.mul_assoc] at h2
    omega
  exact peeledPart hr hs hn hk hno hp hL hlen hc hout hi hj (by omega) had hp'

end
end MixedForest
