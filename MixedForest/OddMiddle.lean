import MixedForest.SevenRows

/-! # Odd central index of the spanning reserve -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem minCharge {A : VSet n} (ha : inside A S) (hd : ∀ x, A x → k ≤ degreeIn G S x) :
    countIn G (diffV S A) + k*card A ≤ countIn G S + countIn G A := by
  by_cases hh : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hh
    have hc := removeOneCard hx
    have hpre := minCharge (A:=without A x)
      (fun _ h => ha _ h.1) (fun _ h => hd _ h.1)
    have ht := lowStep G ha hx
    have he := hd x hx
    rw [←hc,Nat.mul_succ]
    omega
  have he : diffV S A = S := by
    funext x
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun hx =>
      hh (List.length_pos_of_mem (vertexMem.mpr hx))⟩⟩
  rw [emptyCount G (Nat.eq_zero_of_not_pos hh),he,Nat.eq_zero_of_not_pos hh,Nat.mul_zero]
  omega
termination_by card A
decreasing_by omega

theorem minExtra {A U : VSet n} (ha : inside A S) (hu : inside U A)
    (hd : ∀ x, A x → k ≤ degreeIn G S x)
    (hl : ∀ x, A x → U x → k+1 ≤ degreeIn G S x) :
    countIn G (diffV S A) + k*card A + card U ≤ countIn G S + countIn G A := by
  by_cases hh : 0 < card U
  · obtain ⟨x,hx⟩ := cardPos hh
    have h1 := removeOneCard hx
    have h2 := removeOneCard (hu x hx)
    have ht := lowStep G ha (hu x hx)
    have h3 := hl x (hu x hx) hx
    have h4 := minExtra (A:=without A x) (U:=without U x)
      (fun _ h => ha _ h.1) (fun _ h => ⟨hu _ h.1,h.2⟩)
      (fun _ h => hd _ h.1) (fun _ h hn => hl _ h.1 hn.1)
    rw [←h1,←h2,Nat.mul_succ]
    omega
  rw [Nat.eq_zero_of_not_pos hh,Nat.add_zero]
  exact minCharge ha hd
termination_by card U
decreasing_by omega


theorem degreeSumReverse (hs : card S = 2*i+1)
    (hi : 0 < i) (hmin : ∀ x, S x → i-1 ≤ degreeIn H S x) :
    2*i * card (universalSet H S) + (i-1) * card (ordinarySet H S) +
      card (highOrdinary H S i) ≤ 2*countIn H S := by
  have hu := universal_in H S
  have h1 := minCharge (G:=H) (k:=2*i) hu (fun _ h => by
    have := fullDegree (G:=H) h.1 h.2
    omega)
  have h2 := minExtra (G:=H) (k:=i-1) (A:=ordinarySet H S) (U:=highOrdinary H S i)
    (diff_in S _) (fun _ h => h.1) (fun x hx => hmin x hx.1)
    (fun x _ hh => by rw [Nat.sub_add_cancel hi];exact hh.2)
  unfold ordinarySet at *
  rw [diff_diff hu] at h2
  omega

theorem spanHasThree (he : spanExtra F ≤ 0) : 3 ∈ F := by
  unfold spanExtra at he
  split at he <;> first | assumption | omega

theorem liftDegree (h : subgraph G H) (S : VSet n) (x : Fin n) :
    degreeIn G S x ≤ degreeIn H S x :=
  degreeMono (fun _ hh => hh) (fun _ he _ => h _ he) x

theorem fewUniversal (hg : card S = 2*i+1) (hi : 1 ≤ i)
    (hx : S x) (hl : degreeIn H S x ≤ i-1) :
    card (universalSet H S) ≤ i-1 := by
  have hx' : ordinarySet H S x := by
    refine ⟨hx,fun h => ?_⟩
    have := fullDegree (G:=H) hx h.2
    omega
  rw [ordinaryDegree hx'] at hl
  omega

theorem middleMinOdd (hr : Reserved c R u v (allV n))
    (hi : i=3 ∨ i=4) (hm : card (free u v) = 2*i+1)
    (hk : chooseTwo (2*i)+2 ≤ UsesColors c)
    (ha : inside A (free u v)) (ha' : card A=i)
    (hd : ∀ x, A x → degreeIn R (free u v) x ≤ i-1) :
    ∀ x, free u v x → i-1 ≤ degreeIn R (free u v) x := by
  intro x hx
  have hp := hr.price trivial hx
  by_cases hh : countIn R (free u v) + 2*i ≤ UsesColors c
  · omega
  have h1 := cardSubtract ha
  have h2 : card (diffV (free u v) A) = i+1 := by omega
  have h3 := lowCharge ha hd
  have h4 := countCap R (diffV (free u v) A)
  rw [h2] at h4
  rw [ha'] at h3
  apply fullLowDeg ha hd _ (by omega) hx
  rw [h2,ha']
  rcases hi with rfl|rfl
  · change 15+2 ≤ _ at hk
    change 6+2*3 ≤ _
    omega
  · change 28+2 ≤ _ at hk
    change _ ≤ 10 at h4
    change 10+3*4 ≤ _
    omega

theorem oddSaturated (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (hi : i=3 ∨ i=4) (hs : F.sum = 2*i+3)
    (hm : card (free u v) = 2*i+1)
    (hk : chooseTwo (2*i)+2+spanExtra F ≤ UsesColors c)
    (hg : subgraph R H) (hc : ClosedPath H (free u v))
    (hd : ∀ x, free u v x → i-1 ≤ degreeIn R (free u v) x)
    (hu : card (universalSet H (free u v)) = i-1) :
    HasRainbowCopy c F := by
  let S := free u v
  let L := ordinarySet H S
  let U := universalSet H S
  have h1 : ∀ x, S x → i-1 ≤ degreeIn H S x :=
    fun x hx => Nat.le_trans (hd x hx) (liftDegree hg _ _)
  have he : countIn R L ≤ 1 := ordinaryEdgeCap hc hm (by omega) h1 hu hg
  have ht : card L = i+2 := by
    have := cardOrdinary H (free u v)
    unfold L S
    omega
  have hU : inside U S := universal_in _ _
  have hL : inside L S := diff_in _ _
  by_cases hh : countIn R S + 2*i ≤ UsesColors c
  · exact swapOrdinary hr hL (by omega) ht (by
      unfold L ordinarySet;rw [diff_diff hU];exact hu) he hd h2 hs hh
  have hu' : card U = i-1 := hu
  have h3 : countIn R S = countIn R U + countIn R L + size (bipart R U L) := splitEdges R hU
  have h4 := countCap R U
  have ha : apart U L := cutApart _ _
  have h5 := bipartMax R ha
  rw [hu',ht] at h5
  rw [hu'] at h4
  rcases hi with rfl|rfl
  · change 15+2+_ ≤ _ at hk
    change _ ≤ 1 at h4
    have hf := completeOfPrice (G:=R) ha (by rw [hu',ht];omega)
    exact sevenJoined hr h2 (spanHasThree (by omega)) hs hL hU ht hu'
      hf.symm (by omega)
  · change 28+2+_ ≤ _ at hk
    change _ ≤ 3 at h4
    omega

theorem oddCentral (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (hi : i=3 ∨ i=4) (hs : F.sum = 2*i+3)
    (hm : card (free u v) = 2*i+1)
    (hk : chooseTwo (2*i)+2+spanExtra F ≤ UsesColors c)
    (hg : subgraph R H) (hc : ClosedPath H (free u v))
    (ha : inside A (free u v)) (ha' : card A=i)
    (hd : ∀ x, A x → degreeIn H (free u v) x ≤ i-1) :
    HasRainbowCopy c F := by
  have h1 : ∀ x, A x → degreeIn R (free u v) x ≤ i-1 :=
    fun x hx => Nat.le_trans (liftDegree hg _ _) (hd x hx)
  have h2' := middleMinOdd hr hi hm (by omega) ha ha' h1
  have h3 : ∀ x, free u v x → i-1 ≤ degreeIn H (free u v) x :=
    fun x hx => Nat.le_trans (h2' x hx) (liftDegree hg _ _)
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have h4 := fewUniversal hm (by omega) (ha x hx) (hd x hx)
  by_cases hh : card (universalSet H (free u v)) = i-1
  · exact oddSaturated hr h2 hi hs hm hk hg hc h2' hh
  have h5 := hiSum hc hm h3 (by omega)
  have h6 := degreeSumOrdinary hc hm (by omega) h3
  have h6' := degreeSumReverse hm (by omega) h3
  have h7 := cardOrdinary H (free u v)
  have h8 := monoCount hg (free u v)
  have h9 := hr.price trivial (ha x hx)
  have h10 := h1 x hx
  rcases hi with rfl|rfl
  · change 15+2+_ ≤ _ at hk
    exact sevenThin hr h2 (spanHasThree (by omega)) hs hc hg hm
      (by omega) (by omega) (by omega)
  · change 28+2+_ ≤ _ at hk
    omega

end
end MixedForest
