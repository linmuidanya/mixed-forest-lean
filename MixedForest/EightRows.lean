import MixedForest.SmallJoin

/-! # A six-row shortcut for two prescribed odd pieces -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem fullOfDegree (hx : S x) (hd : card S ≤ degreeIn G S x + 1) :
    universalSet G S x := by
  have hh : neighbors (induced G S) x = without S x := by
    apply eqOfCard (fun _ h => ⟨(indAdj.mp h).2.2,(adjNe h).symm⟩)
    have := removeOneCard hx
    unfold degreeIn deg at hd
    omega
  refine ⟨hx,fun y hy hne => ?_⟩
  have hy' : neighbors (induced G S) x y := hh.symm ▸ (show without S x y from ⟨hy,hne.symm⟩)
  exact (indAdj.mp hy').1

/-- In six rows with eleven edges and at most three vertices of degree
at least four, deleting any specified vertex leaves a path of order five. -/
theorem sixRows (ht : card T = 6) (he : 11 ≤ countIn R T)
    (hz : T z) (htt : inside T S)
    (hhigh : card (diffV S A) ≤ 3)
    (hd : ∀ x, A x → degreeIn R S x ≤ 3) :
    hasPath R (without T z) 5 := by
  let L := without T z
  have hL : card L=5 := by have := removeOneCard hz;unfold L;omega
  have h1 : countIn R T = countIn R L + degreeIn R T z := eraseCount R T z
  have h2 := usualBound (G:=R) hz
  apply Classical.byContradiction
  intro hn
  have hn' : ¬hasPath R L (card L) := by rw [hL];exact hn
  obtain ⟨i,X,_,hi,hii,hX,hX',hx,_⟩ := smallSets (by omega) hn'
  have h3 := countRemoveLow hX (Nat.le_of_eq hX'.symm) hx
  rw [hL] at h3
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · change countIn R L ≤ 6 at h3
    have hh := fullOfDegree (G:=R) hz (by omega)
    have h4 := cardSubtract hX
    have h5 : card (diffV L X)=4 := by omega
    have h6 := priceAtEquality hX hx (by rw [h5,hX'];change 6+0*1 ≤ _;omega)
    have h7 : inside (diffV L X) (diffV S A) := by
      intro y hy
      refine ⟨htt _ hy.1.1,fun hy' => ?_⟩
      have hd' := hd y hy'
      have h8 := coreCliqueMin hy h6.2.1
      have h9 := degreeMono (diff_in L X) (G:=R) (H:=R) (fun _ h _ => h) y
      have h10 := eraseDegree R hz hy.1.1 hy.1.2
      rw [ite_eq_left (hh.2 y hy.1.1 hy.1.2.symm)] at h10
      have h11 := degreeMono htt (G:=R) (H:=R) (fun _ h _ => h) y
      unfold L at *
      omega
    have := cardMono h7
    omega
  change countIn R L ≤ 5 at h3
  omega

theorem eightRows (h : IsMixed F) (h2 : 2 ∈ F) (hs : F.sum = 10)
    (hr : Reserved c R u v (allV n)) (hm : card (free u v) = 8)
    (hk : 23 + spanExtra F ≤ UsesColors c)
    (ha : inside A (free u v)) (ha' : card A = 5)
    (hd : ∀ x, A x → degreeIn R (free u v) x ≤ 3) :
    HasRainbowCopy c F := by
  let S := free u v
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have hp := hr.price trivial (ha x hx)
  have hxp := hd x hx
  by_cases hh : countIn R (free u v) + 8 ≤ UsesColors c
  · exact spanningPriceMin (i:=4) h h2 hs hr hm (by decide)
      (by change 21+2 ≤ _;omega) hh (by omega)
  have h1 := cardSubtract ha
  have hH : card (diffV S A) = 3 := by unfold S;omega
  have he : 16 + spanExtra F ≤ countIn R S := by unfold S;omega
  by_cases hg : countIn R S ≥ 17 ∨ countIn R A = 0
  · have hg' : card A * card (diffV S A) ≤ size (bipart R A (diffV S A)) + 2 := by
      unfold S at *
      rcases hg with h17|h0
      · obtain ⟨ht,he⟩ := budgetLow (j:=1) ha hd hH (by rw [ha'];change 3+3*5 ≤ _;omega)
        omega
      obtain ⟨_,he'⟩ := budgetLow (j:=2) ha hd hH (by rw [ha']; change 3+3*5 ≤ _;omega)
      omega
    exact packLow (i:=4) h h2 hs hr.full hr.pair (by decide) ha (diff_in _ _)
      (cutApart _ _) ha' hH hg'
  have hH3 := spanHasThree (F:=F) (by omega)
  obtain ⟨p,q,ha1,ha2,hpq⟩ := someEdge (G:=R) (S:=A) (by omega)
  have hpS := ha _ ha1
  have hqS := ha _ ha2
  have hprice := hr.price trivial hqS
  have hdeg : 2 ≤ degreeIn R S q := by unfold S at *;omega
  obtain ⟨z,hz,hzq,hzp⟩ := hasOther hdeg p
  have hP := path3 hpS hqS hz hpq hzq hzp.symm
  let T := without (without S p) q
  have hT : inside T S := fun _ h => h.1.1
  have hT' : card T = 6 := by
    have := removeOneCard hpS
    have := removeOneCard (x:=q) (X:=without S p) ⟨hqS,(adjNe hpq).symm⟩
    unfold T S at *
    omega
  have ht : 11 ≤ countIn R T := by
    have h1 := eraseCount R S p
    have h2 := eraseCount R (without S p) q
    have h3 := eraseDegree R hpS hqS (adjNe hpq).symm
    rw [ite_eq_left hpq] at h3
    have := hd _ ha1
    have := hd _ ha2
    unfold T S at *
    omega
  obtain ⟨Q,hQ,hl⟩ := sixRows hT' ht (z:=z) ⟨⟨hz,hzp⟩,(adjNe hzq).symm⟩
    hT (by omega) hd
  apply threePack hr.full hr.pair hP (pathWiden hQ (fun _ h => hT _ h.1))
    _ h2 hH3 (by decide) rfl (by omega)
  intro y hy hy'
  have hg' := hQ.2.2.1 _ hy'
  change y ∈ [p,q,z] at hy
  simp [hg'.1.1.2,hg'.1.2,hg'.2] at hy


theorem spanNine (h : IsMixed F) (h2 : 2 ∈ F) (hl : 9 ≤ F.sum) :
    antiRamsey F.sum F = mixedValue F.sum F := by
  by_cases hv : 12 ≤ F.sum
  · exact spanTwelve h h2 hv
  apply Nat.le_antisymm _ (classification_lower F.sum F h (Nat.le_refl _))
  rw [mixedValue_spanning h2]
  apply arBound.mpr
  intro c hno
  change UsesColors c ≤ chooseTwo (F.sum-3) + 1 + spanExtra F
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨R,u,v,hr⟩ := getReserve c (by omega)
  have hm := free_card (adjNe hr.pair)
  have hnp : ¬hasPath R (free u v) (card (free u v)) :=
    fun h => hno (pathAndPair hr.full hr.pair h2 h hm)
  obtain ⟨H,hg,hc⟩ := pathClosure (by omega) hnp
  obtain ⟨i,A,B,hi,hii,ha,hA,hAd,hb,hB,hBd⟩ := hc.indices (by omega)
  have hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1 :=
    fun x hx => Nat.le_trans (liftDegree hg _ _) (hAd x hx)
  have he : ∀ x, B x → degreeIn R (free u v) x ≤ card (free u v)-i-1 :=
    fun x hx => Nat.le_trans (liftDegree hg _ _) (hBd x hx)
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have hdx := hd x hx
  have hp := hr.price trivial (ha x hx)
  have hi' : 2 ≤ i := by
    apply Nat.le_of_not_gt
    intro h1
    exact hno (isolatedFinish hr h2 rfl hl (by omega) (ha _ hx) (by omega))
  have hrange : (card (free u v) = i+5 ∧ i≤3) ∨ card (free u v) = 2*i+1 ∨
      (card (free u v) = 8 ∧ i=4) := by
    have hq := countRemoveLow ha (Nat.le_of_eq hA.symm) hd
    have hq' := indexIneq (m:=card (free u v)) (r:=card (free u v)-2*i)
      (a:=spanExtra F) hi (by omega) (by rw [show card (free u v)-1=F.sum-3 by omega];omega)
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl <;> omega
  apply hno
  rcases hrange with ⟨h1,hsmall⟩|h1|⟨h1,rfl⟩
  · rw [show card (free u v)-i-1=4 by omega] at he
    exact belowMiddle hr h2 (by omega) (by omega) h1 (by rw [show i+4=F.sum-3 by omega];omega)
      ha hA hb (by omega) hd he
  · exact oddCentral hr h2 (by omega) (by omega) h1 (by rw [show 2*i=F.sum-3 by omega];omega)
      hg hc ha hA hAd
  rw [show card (free u v)-4-1=3 by omega] at he
  rw [show F.sum-3=7 by omega] at ht
  change 21+1+_ < _ at ht
  exact eightRows h h2 (by omega) hr h1 (by omega) hb (by omega) he

end
end MixedForest
