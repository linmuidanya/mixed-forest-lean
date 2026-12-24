import MixedForest.FullOne

/-! # Completing the residual odd and even paths -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {s d g M E : Nat} {P : WalkList n}

theorem residualLength (hs : 3 ≤ s) (hm : 2*s+2 ≤ M)
    (hl : splitValue M (s-1)+1 ≤ E) :
    (s+1)*(M-1) ≤ 2*E := by
  have hh := splitExact (b:=s-1) (n:=M) (by omega)
  rw [show s-1+1=s by omega] at hh
  have ht := twiceChoose s
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 3+a-1=a+2 by omega] at hh hl
  have h1 := Nat.mul_le_mul_left a hm
  have h2 := congrArg ((3+a+1)*·) (show M-1+1=M by omega)
  have := Nat.zero_le (a*a)
  grind

theorem residualCycle (hs : 3 ≤ s) (hS : 2*s+2 ≤ card S)
    (hl : splitValue (card S) (s-1)+1 ≤ countIn G S) :
    ∃ P, longestCycle G S P ∧ s+1 ≤ P.length ∧
      ∀ B, inside B S → inside (verts P) B → card B < card S →
        sealedSet G S B → s+2 ≤ P.length := by
  have hh := residualLength hs hS hl
  have h0 := congrArg (s*·) (show card S-1+1=card S by omega)
  rw [Nat.mul_succ] at h0
  rw [Nat.add_mul,Nat.one_mul] at hh
  obtain ⟨P,hp,hL⟩ := cycleMax (k:=s) (G:=G) (S:=S) (by omega) (by omega) (by omega)
  refine ⟨P,hp,hL,?_⟩
  intro B hb hi ht he
  by_cases ha : P.length=s+1
  · have h1 := cardSubtract hb
    have h2 : 0 < card B := by rw [←cardList hp.1.2.1] at hL;have := cardMono hi;omega
    have h3 := cycUpper hp hb h2
    have h4 := cycUpper hp (diff_in S B) (by omega)
    rw [ha] at h3 h4
    have h5 : countIn G S = countIn G B + countIn G (diffV S B) := by
      unfold countIn
      apply splitSize
      · intro e
        constructor
        · rintro ⟨hE,hx,hy⟩
          have h6 := he e.val.1 e.val.2
          have h7 := he e.val.2 e.val.1
          have h8 := edgeAdj hE
          have h9 := adjSym h8
          unfold induced endsIn diffV
          grind
        exact fun t => t.elim (fun h => ⟨h.1,hb _ h.2.1,hb _ h.2.2⟩)
          (fun h => ⟨h.1,h.2.1.1,h.2.2.1⟩)
      exact fun _ h h' => h'.2.1.2 h.2.1
    have h6 := congrArg ((s+1)*·) (show card B-1+(card (diffV S B)-1)+1=card S-1 by omega)
    rw [Nat.mul_succ,Nat.mul_add,Nat.add_mul s 1 (card S-1),Nat.one_mul] at h6
    omega
  omega

theorem attachAtReserve (hr : rep c R) (ha : adj R u v)
    (hp : Packs R (free u v) F) : HasRainbowCopy c (F++[2]) :=
  (hp.append (Packs.single (exactSupport (pathOfAdj ha)) rfl)
    (fun _ h he => (List.mem_cons.mp he).elim h.1 (fun h' => h.2 (List.mem_singleton.mp h')))).rainbowCopy hr


theorem groupedTight (hr : Reserved c R u v (allV n))
    (hs : 3 ≤ s) (hm : 2*s+2 ≤ card (free u v))
    (ht : 5*s ≤ 2*card (free u v)+1)
    (hk : UsesColors c = splitValue (card (free u v)) (s-1)+1+(2*s-1))
    (hc : component R (free u v) B) (hp : longestCycle R (free u v) P)
    (hlen : P.length ≤ 2*s)
    (hl : card (diffV (free u v) B)>0 → s+2 ≤ P.length)
    (hx : 0 < card (diffV (free u v) B) →
      2*countIn R (diffV (free u v) B)+(2*s+2-P.length) ≤
        (2*s+2-P.length)*card (diffV (free u v) B))
    (hu : splitValue (card (free u v)) (s-1)+1 ≤ countIn R (free u v))
    (ha : inside A B) (hj : 1 ≤ j) (hj' : j ≤ s-1)
    (he : card A+j=2*s) (hpeel : peels R B A j) :
    card (diffV (free u v) B)=0 ∧ j=s-1 ∧
    chooseTwo (card A)+j*(card (free u v)-card A) ≤ countIn R (free u v) := by
  obtain ⟨hE,hM⟩ := componentSplit hc
  have hble := cardMono ha
  have hb := countCap R A
  have hg := peelCount ha hpeel
  have hmain := peeledAverage (s:=s) hj he (by omega) hble (Nat.le_trans hg (Nat.add_le_add_right hb _))
  have hz : card (diffV (free u v) B)<s := by
    by_cases hz : 0 < card (diffV (free u v) B)
    · have h1 := hx hz
      have h2 := hl hz
      have h3 := Nat.mul_le_mul_right (card (diffV (free u v) B)-1) (show 2*s+2-P.length ≤ s by omega)
      have h4 (d : Nat) := congrArg (d*·)
        (show card (diffV (free u v) B)-1+1=card (diffV (free u v) B) by omega)
      have h5 := h4 s
      have h6 := h4 (2*s+2-P.length)
      rw [Nat.mul_succ] at h5 h6
      exact smallExterior hs hm hM.symm hmain
        (K:=countIn R (diffV (free u v) B)) (by omega) (by omega)
    omega
  have h0 := cycUpper hp (A:=A) (fun i h => hc.1 i (ha i h)) (by omega)
  have hg' := fun h => exteriorGap he (by omega) h hz hb h0 (hx h)
  apply mixedIndexChoice hs he hj hj' hm ht hM.symm hble hz (emptyCount R) hb hg' hu (by omega)
  · intro ht hv
    subst j
    have := priceSmallIndex hr hc ha hpeel hv
    omega
  intro hJ hz'
  have hcap : 2*countIn R (diffV (free u v) B) <
      (2*s+2-P.length)*card (diffV (free u v) B) := by
    have h1 := hx hz'
    omega
  have := meanPrice hr (fun _ h => h.1) (diffClosed hc) hcap (by
    by_cases he0 : 2*s+2-P.length=0
    · rw [he0,Nat.zero_mul] at hcap;omega
    omega)
  omega


theorem groupLate (hs : 3 ≤ s) (hi : 1 ≤ i) (hj : 1 ≤ j) (he : s=i+j)
    (hn : 2*s+4 ≤ n) (hk : twoTarget s n ≤ UsesColors c)
    (hlate : UsesColors c < pairTarget s n)
    (hfold : HasRainbowCopy c [2*i+2,2*j]) : HasRainbowCopy c [2*i+1,2*j,2] := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨R,u,v,hr⟩ := getMerged c (by omega)
  have hm := free_card (adjNe hr.pair)
  obtain ⟨hK,ht⟩ := twoLate (by omega) hn hk hlate
  have hd := twoBlockPrice hr.toReserved hi hj (by omega) (fun _ => by omega) hfold hno
  rw [← he] at hd
  have hh := twoLinear (s:=s) (M:=card (free u v)) (by omega) (by omega)
  rw [hm] at hh
  have hu : splitValue (card (free u v)) (s-1)+1 ≤ countIn R (free u v) := by omega
  have hf : [2*i+1,2*j,2].sum = 2*s+3 := by simp;omega
  have hpath : ¬hasPath R (free u v) (2*s+1) :=
    fun h => hno (pathAndPair hr.full hr.pair (by simp) h (by simp;omega))
  obtain ⟨P,hp,hL,hL'⟩ := residualCycle hs (by omega) hu
  have hlen : P.length ≤ 2*s :=
    Nat.le_of_not_gt (fun h => hpath (pathLengthDown (dcOpen hp.1).1 (by omega) h))
  obtain ⟨B,hc,ha,hb⟩ := cycleComponent hp.1
  by_cases hv : card B=2*s
  · exact fullTwoPart hr hs hn hk hlate (by simp) hf hno hd hp hL hc ha hv
  have hout := componentExterior hr (by simp;omega) hno hp.1 hc ha (by omega)
  rw [hf,show 2*s+3-1=2*s+2 by omega] at hout
  obtain ⟨hE,hM⟩ := componentSplit hc
  have havoid : ¬hasPath R B (2*s+1) := by
    rintro ⟨Q,hq,hlen⟩
    exact hpath ⟨Q,pathWiden hq hc.1,hlen⟩
  have hclose : ∀ A t, inside A B → 1 ≤ t → t ≤ s-1 → card A+t=2*s → peels R B A t → False := by
    intro A t ha' ht₁ ht₂ had hpeel
    obtain ⟨hz,ht',hEq⟩ := groupedTight hr.toReserved hs (by omega) (by omega)
      (by omega) hc hp hlen (fun _ => hL' _ hc.1 ha (by omega) (compClosed hc))
      hout hu ha' ht₁ ht₂ had hpeel
    have hcA : card A=s+1 := by omega
    rw [ht',hcA,show card (free u v) = card B by omega] at hEq
    rw [ht'] at hpeel
    have he' := emptyCount R hz
    have hpack := peelPack hi hj he ha' hpeel hcA (by omega) (by omega) havoid
    exact hno (attachAtReserve hr.full hr.pair (hpack.mono hc.1))
  by_cases hsmall : card B < 2*s
  · apply hclose B (2*s-card B) (fun _ h => h) (by omega) (by omega) (by omega)
    intro U _ hu hgt
    exact (Nat.not_lt_of_ge (cardMono hu) hgt).elim
  rcases componentCore hc.2.1 (by omega) (by omega) havoid with hcore|⟨A,t,hi',ht',ht'',had,hp'⟩
  · rw [show (2*s-1)/2=s-1 by omega] at hcore
    rw [hE,hM,splitRowsAdd (by omega)] at hu
    by_cases hz : card (diffV (free u v) B)=0
    · rw [hz,Nat.mul_zero,emptyCount _ hz] at hu
      omega
    have h1 := hout (by omega)
    have h2 := Nat.mul_le_mul_right (card (diffV (free u v) B))
      (show 2*s+2-P.length ≤ 2*(s-1) by omega)
    rw [Nat.mul_assoc] at h2
    omega
  exact hclose A t hi' ht' (by omega) had hp'

end
end MixedForest
