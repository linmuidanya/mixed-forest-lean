import MixedForest.SpareEdge

/-! # Arbitrarily many triples and arbitrarily many disjoint edges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem batch_step_upper (hn : 3*(k+2)+2*(t+2)<n)
    (h1 : antiRamsey (n-1) (batch (k+2) (t+2))+1=batchPrice (k+2) (t+2) (n-1))
    (h₂ : antiRamsey (n-2) (batch (k+2) (t+1))+1=batchPrice (k+2) (t+1) (n-2))
    (h₃ : antiRamsey n (batch (k+1) (t+3))+1=batchPrice (k+1) (t+3) n)
    (h₄ : antiRamsey (n-4) (batch (k+1) (t+2))+1=batchPrice (k+1) (t+2) (n-4)) :
    antiRamsey n (batch (k+2) (t+2))+1=batchPrice (k+2) (t+2) n := by
  have hm := (batch_mixed (k:=k+2) (t:=t+2) (by omega) (by omega)).1
  have hl := classification_lower n _ hm (by rw [(batch_counts _ _).1];omega)
  have hv := batch_value (n:=n) (k:=k+2) (t:=t+2) (by omega) (by omega) (by omega)
  rw [hv.symm]
  congr 1
  apply Nat.le_antisymm _ hl
  apply arBound.mpr
  intro c hc
  apply Nat.le_of_not_gt;intro hgt
  have hkn : batchPrice (k+2) (t+2) n ≤ UsesColors c := by omega
  have hkn' : antiRamsey (n-1) (batch (k+2) (t+2)) < UsesColors c := by
    have := batch_before (k+2) (t+2) n;omega
  have ht : HasRainbowCopy c (batch (k+1) (t+3)) := by
    have hh := batch_starter (k:=k+2) (t:=t+2) (by omega) (by omega) n
    rw [show k+2-1=k+1 by omega,show t+2+1=t+3 from rfl] at hh
    exact Classical.byContradiction fun hh' => by
      have := arWitness (show avoids c (batch (k+1) (t+3)) from hh');omega
  obtain ⟨G,S,hG,hS⟩ := tilesByCopy ht
  obtain ⟨Z,B,hZ,hB,hs,_⟩ := hS.pairSplit
  have hno : ¬Packs G (allV n) (threes (k+2) ++ twos (t+2)) :=
    fun he => hc ((he.perm List.perm_append_comm).rainbowCopy hG)
  have ha : BatchSeat G Z B (k+1) (t+2) := ⟨hZ,hB,hs,hno⟩
  have hc' : ¬HasRainbowCopy c (2::batch (k+2) (t+1)) := hc
  have h1' : antiRamsey (n-1) (2::batch (k+2) (t+1)) < UsesColors c := hkn'
  have hF := batch_pair_drop (k:=k+2) (t:=t+2) (by omega) (by omega) hn
  rw [show t+2-1=t+1 by omega] at hF
  have hd := forcedDegree (k:=k+2+(if t+2=2 then 0 else 1)) hG hc' h1' (by omega)
  have hmore := ha.more hn (fun v => by have := (hd v).1;omega) (by
    intro hn' v
    have he := batch_first_drop (k:=k+2) (t:=t+2) (by omega) (by omega) hn'
    rw [show t+2-1=t+1 by omega] at he
    exact (forcedDegree (k:=3*(k+2)-3) hG hc' h1' (by omega) v).1)
  obtain ⟨Z',B',x,y,ha',hx,hy,hxy⟩ := expandedSeat hmore hno
  have he : ExtraEdge G Z' B' k (t+1) := ⟨ha',x,y,hx,hy,hxy⟩
  have hz : 4≤card Z' := by rw [he.count.1];omega
  obtain ⟨z,hz'⟩ := cardPos (S:=Z') (by omega)
  have hZ' (w) (hw : Z' w) := he.saturation (fun v => by have := (hd v).1;omega) hw
  have hzz := hZ' z hz'
  have ht : t=0 := by
    have hh := (hd z).1
    split at hh <;> omega
  subst t
  simp only [Nat.zero_add] at h₄ hkn
  obtain ⟨u,hu⟩ := (hd z).2 hzz
  have hs' := batch_center_drop (k:=k+2) (by omega) (n:=n) (by omega)
  rw [show k+2-1=k+1 by omega] at hs'
  have hi := universalTriple (x:=u) (J:=batch (k+1) 2) (k:=k+1) hG hu hz
    (fun w hw => Nat.le_of_eq (hZ' w hw)) (by omega)
  apply hc
  exact rainbowContain (perm_contained
    (show (batch (k+2) 2).Perm (3::batch (k+1) 2) from
      List.perm_append_comm.trans (List.Perm.cons _ List.perm_append_comm))) hi

theorem batchAll (m : Nat) (hm : 3*k+2*t≤m) (hk : 1≤k) (ht : 1≤t)
    (hn : 3*k+2*t≤n) : antiRamsey n (batch k t)+1=batchPrice k t n := by
  induction m generalizing k t n with
  | zero => omega
  | succ m ih =>
    by_cases ht' : t=1
    · subst t
      rw [←batch_value hk ht hn,show batch k 1=shortOrders k from rfl]
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [triplesOnePair i (by omega)]
    by_cases hk' : k=1
    · subst k
      have hh := batch_mixed (k:=1) (by decide) ht
      rw [←batch_value hk ht hn,oneOddWithPair hh.1 (batch_counts _ _).2.2.2.1 hh.2.1
        (by rw [(batch_counts _ _).1];omega)]
    obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show 2≤t by omega)
    rw [Nat.add_comm 2] at hk' ht'
    subst_vars
    induction n with
    | zero => omega
    | succ n ih' =>
      by_cases he : n+1=3*(k+2)+2*(t+2)
      · have hh := (batch_mixed (k:=k+2) (t:=t+2) (by omega) (by omega)).1
        rw [←batch_value (by omega) (by omega) hn,he,←(batch_counts _ _).1,
          spanningClassification hh]
      exact batch_step_upper (by omega) (ih' (by omega))
        (ih (by omega) (by omega) (by omega) (by omega)) (ih (by omega) (by omega) (by omega) (by omega))
        (ih (by omega) (by omega) (by omega) (by omega))

theorem batchClassification (hk : 1≤k) (ht : 1≤t) (hn : 3*k+2*t≤n) :
    antiRamsey n (batch k t)=mixedValue n (batch k t) := by
  have := batchAll n hn hk ht hn
  have := batch_value hk ht hn
  omega


theorem batchPerm (hf : ∀ i∈F, i≤3 ∧ 2≤i) :
    F.Perm (batch (oddCount F) (evenCount F)) := by
  induction F with
  | nil => exact .nil
  | cons i F ih =>
    have hh := ih (fun j hj => hf j (by simp [hj]))
    have hi : i=2 ∨ i=3 := by have := hf i (by simp);omega
    rcases hi with rfl|rfl
    · rw [oddCount,evenCount, show 2%2+oddCount F=oddCount F by omega,
        show 1-2%2+evenCount F=evenCount F+1 by omega,batch_step]
      exact .cons _ hh
    rw [oddCount,evenCount,show 3%2+oddCount F=oddCount F+1 by omega,
      show 1-3%2+evenCount F=evenCount F by omega,batch,threes_step]
    exact ((List.Perm.cons _ hh).trans
      (List.Perm.cons _ List.perm_append_comm)).trans
      (List.perm_append_comm (l₁:=3::threes (oddCount F)) (l₂:=twos (evenCount F)))

theorem shortClassification (h : IsMixed F) (hf : ∀ i∈F, i≤3) (hn : F.sum≤n) :
    antiRamsey n F = mixedValue n F := by
  have hp := batchPerm (fun i hi => ⟨hf i hi,h.1 _ hi⟩)
  have H := perm_total hp
  rw [(batch_counts _ _).1] at H
  rw [perm_ar hp hn,perm_value hp]
  apply batchClassification
  · obtain ⟨a,ha,ha'⟩ := h.2.1
    apply Nat.le_of_not_gt;intro he
    have h' := hp.mem_iff.mp ha
    rw [show oddCount F=0 by omega] at h'
    simp [batch,threes,twos,List.mem_replicate] at h';omega
  · obtain ⟨a,ha,ha'⟩ := h.2.2
    apply Nat.le_of_not_gt;intro he
    have h' := hp.mem_iff.mp ha
    rw [show evenCount F=0 by omega] at h'
    simp [batch,threes,twos,List.mem_replicate] at h';omega
  omega

end
end MixedForest
