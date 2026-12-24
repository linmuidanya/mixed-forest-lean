import MixedForest.SeatCost

/-! # All numbers of triples with one genuine independent edge -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Q : VSet n}

theorem BestFold.positive (h : BestFold G Q B k) (hmin : ∀ z, 0 < deg G z)
    (hx : outside (unionV Q B) x) :
    ∃ v, B v ∧ adj G x v := by
  have he := h.sealed x
  obtain ⟨v,hv⟩ := cardPos (S:=neighbors G x) (hmin _)
  have hh : Q v ∨ B v := Classical.byContradiction fun hn => he _ hx hn hv
  exact ⟨v,hh.resolve_left (fun hq => h.offFour _ _ hx hq hv),hv⟩

theorem BestFold.atLeastTwo (h : BestFold G Q B (k+1)) (hmin : ∀ z, 0 < deg G z)
    (hn : card (unionV Q B)+2 ≤ n)
    (hnd : ∀ a b z, memberTriple G B (k+1) a b z →
      ∀ x y, outside (unionV Q B) x → outside (unionV Q B) y → x≠y →
        adj G x b → adj G y b → False) : 1 ≤ k := by
  by_cases he : k=0
  · subst k
    obtain ⟨x,y,hx,hy,hne⟩ := twoVerts (A:=outside (unionV Q B)) (by
      have := cardOutside (unionV Q B);omega)
    obtain ⟨a,b,z,ht⟩ := tripleChoice h.rest
    have hv := h.measure.2.1
    have ht' := eqOfCard ht.1.2.2.1 (by rw [cardList ht.1.2.1,hv];exact Nat.le_refl _)
    obtain ⟨u,hu,had⟩ := h.positive hmin hx
    obtain ⟨v,hv',had'⟩ := h.positive hmin hy
    rw [←ht'] at hu hv'
    obtain ⟨rfl,rfl⟩ := h.common ht hx hy hne hu hv' had had'
    exact (hnd a _ z ht x y hx hy hne had had').elim
  omega

theorem BestFold.absurd (h : BestFold G Q B (k+1)) (hG : rep c G) (hn : 3*k+9 ≤ n)
    (hmin : ∀ z, 0 < deg G z)
    (hk : shortPrice (k+1) n ≤ UsesColors c)
    (hAR : antiRamsey (n-4) (shortOrders (k+1)) + 1 = shortPrice k (n-4))
    (hno : ¬HasRainbowCopy c (shortOrders (k+2))) : False := by
  let S := unionV Q B
  let W := outside S
  have ⟨hq,hb,hs⟩ := h.measure
  have hn' : card S+2 ≤ n := by unfold S;omega
  have hd := shortDrop (k:=k) hn
  have hnd' : ∀ a b z, memberTriple G B (k+1) a b z →
      ∀ x y, W x → W y → x≠y → adj G x b → adj G y b → False :=
    fun _ _ _ ht _ _ hx hy hne had hbd => preventDonors h.toFrame hG
      (fun i hi => Classical.byContradiction hi) (by omega) hno ht hx hy hne had hbd
  have h1 := h.atLeastTwo hmin hn' hnd'
  have h2 := h.allSwaps hmin hn' hnd'
  have hQ : inside Q S := fun _ h => .inl h
  have hS : diffV S Q=B := by
    have ht := h.sep
    funext x;apply propext;unfold S unionV diffV;have := ht x;grind
  have he : contacts G W S=contacts G B W := by
    rw [contacts_comm, contacts_split G hQ
      (show apart S W from fun _ h h' => h' h),h.offFour.flip.zero,hS,Nat.zero_add]
  obtain ⟨x,hx⟩ := cardPos (S:=W) (by have := cardOutside S;unfold W;omega)
  have hp : 1 ≤ contacts G W S := by
    have := contactsVertexBound hx h.sealed hmin hn';exact Nat.le_trans (by omega) this
  have hc := Nat.le_trans (Nat.le_max_left _ _) hk
  have ht := shortSize (k+2)
  let A := interSet B (exposedLow G Q S)
  apply exposedImpossible (S:=S) (A:=A) (B:=Q) hG (by simp [shortOrders])
    (by simp [shortOrders,threes_step]) (by unfold S;omega) (by omega) (by unfold S;omega)
    (by rw [show card S-2=3*(k+1)+2 by unfold S;omega];exact hc) hno h.sealed
    (fun _ ha => .inr ha.1) hQ (fun _ ha hq => h.sep _ hq ha.1)
    (fun _ _ ha => ha.2.1 _) hq _ (fun _ ha => ha.2.2) hp
  rw [show outside S=W from rfl,he];exact h2


theorem firstFailureDegree (hr : rep c G) (hn : ¬HasRainbowCopy c F)
    (hk : antiRamsey (n-1) F < UsesColors c) (x : Fin n) :
    0 < deg G x := by
  have he := eraseCount G (allV n) x
  have h1 := removeOneCard (X:=allV n) (x:=x) trivial
  rw [cardAll] at h1
  rw [countAllEdges,repSize hr] at he
  have hh : degreeIn G (allV n) x ≤ deg G x := cardMono fun _ h => (indAdj.mp h).1
  apply Nat.lt_of_not_ge; intro h
  apply hn
  exact (countCopy (R:=G) (F:=F) (S:=without (allV n) x) hr.1
    (by rw [show card (without (allV n) x)=n-1 by omega];omega)).forget

theorem shortStep (hn : 3*k+9 ≤ n)
    (h1 : antiRamsey (n-1) (shortOrders (k+2))+1=shortPrice (k+1) (n-1))
    (h4 : antiRamsey (n-4) (shortOrders (k+1))+1=shortPrice k (n-4)) :
    antiRamsey n (shortOrders (k+2))=mixedValue n (shortOrders (k+2)) := by
  have ht := shortValue (k:=k+1) (n:=n) (by omega)
  apply Nat.le_antisymm _ (classification_lower n _ (shortMixed (k+1)) (by rw [shortSize];omega))
  apply arBound.mpr
  intro c hno
  apply Nat.le_of_not_gt; intro hk
  have hk' : shortPrice (k+1) n ≤ UsesColors c := by rw [←ht];exact hk
  have hf : HasRainbowCopy c (4::threes (k+1)) := by
    apply Classical.byContradiction; intro ha
    have hh := fold4Value hn
    have hh' := arWitness (show avoids c (4::threes (k+1)) from ha)
    omega
  obtain ⟨G,Q,B,hG,h⟩ := chooseBestFold hf hno
  have hmin := firstFailureDegree (F:=shortOrders (k+2)) hG hno
    (by have := shortBefore (k+1) n; omega)
  exact h.absurd hG hn hmin hk' h4 hno

/-- The one-edge family of Wang's short-path theorem, proved here
by folding the edge with a triple, then maximizing the outside cut. -/
theorem triplesOnePair (k : Nat) (hn : 3*k+5 ≤ n) :
    antiRamsey n (shortOrders (k+1))=mixedValue n (shortOrders (k+1)) := by
  induction k generalizing n with
  | zero =>
    exact twoBudget (shortMixed 0) (by decide) (by rw [shortSize];omega)
  | succ k ih =>
    induction n with
    | zero => omega
    | succ n ih' =>
      by_cases hs : n+1=(shortOrders (k+2)).sum
      · rw [hs];exact spanningClassification (shortMixed _)
      rw [shortSize] at hs
      apply shortStep (by omega)
      · rw [Nat.add_sub_cancel,ih' (by omega)]
        exact shortValue (by omega)
      rw [ih (by omega)]
      exact shortValue (by omega)

end
end MixedForest
