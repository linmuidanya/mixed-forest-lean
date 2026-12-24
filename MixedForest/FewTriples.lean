import MixedForest.ClipArithmetic

/-! # A third odd path with one triple, using only the two-odd theorem -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}

theorem extraLong (h : ∀ i∈F, 2≤i) :
    F.length+longer F≤matchingBudget F := by
  induction F with
  | nil => simp [longer,matchingBudget]
  | cons i F ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    rw [List.length_cons,longer,matchingBudget];split <;> omega

theorem fewFold (h : IsMixed F) (h₂ : 2∈F) (hl : F.length<matchingBudget F)
    (hn : F.sum<n) (hq : oddCount F=3) (hb : matchingBudget F=b+2)
    (hb' : b=3 ∨ b=4) (he : 2*b+10≤n)
    (hc : mixedValue n F<UsesColors c) (hno : ¬HasRainbowCopy c F) :
    ∃ G L,rep c G ∧ n≤card L+2*b+9 ∧ ∀ i,L i → deg G i≤b-2 := by
  obtain ⟨a,J,ha,hp,hj,he'⟩ := chooseOddToFold h h₂ hl
  have hh := perm_total hp
  rw [List.sum_cons,List.sum_cons] at hh
  obtain ⟨hm,ho⟩ := oneFoldList h (by omega) hp
  have hm' := perm_parameters hp
  have hu := hm'.1;have hq' := hm'.2.1
  simp only [oddCount,matchingBudget] at hu hq'
  have h₀ := hp.length_eq
  rw [List.length_cons,List.length_cons] at h₀
  have ht := count_components J
  have := extraLong hj
  have hf : antiRamsey n ((2*a+2)::J)=mixedValue n ((2*a+2)::J) := by
    by_cases hz : 2∈(2*a+2)::J
    · exact twoOddWithPair hm hz (by omega) (by rw [List.sum_cons];omega)
    apply noPairAtMostOneLong hm hz _ (by rw [List.sum_cons];omega)
    rw [longer];split <;> omega
  obtain ⟨G,W,A,B,hG⟩ := getSingleFold (foldedCopy hp hn hf hc)
    (fun ht => hno (rainbowContain (perm_contained hp) ht)) ha
  have hw := hG.sizes.1
  have hN := sum_eq_twice_budget_add_oddCount F
  have hd := peelForbiddenAt hG he' hj (by omega) (by rwa [←perm_value hp])
    (fun _ h₂ ho h' hN => twoOddWithPair h' h₂ (by omega) hN)
  obtain ⟨U,hi,hL,hx⟩ := hG.stack.light hj hd
  refine ⟨_,U,hG.full,by omega,?_⟩
  intro i hi'
  have := hx i hi'
  have := hG.degree (hi i hi')
  omega

theorem smallThirdTriple {n : Nat}
    (h : IsMixed F) (h₂ : 2∈F) (h₃ : 3∈F) (hq : oddCount F=3)
    (hb₀ : matchingBudget F≤6) (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases h' : F.sum=n
  · subst n;exact spanningClassification h
  have hs : F.sum<n := by omega
  have h₀ := matchedOrders h.1
  by_cases ht : F.length=matchingBudget F
  · exact shortClassification h (h₀.2 ht) hn
  have := count_components F
  have := count_even_pos.mpr h.2.2
  let b := matchingBudget F-2
  have hb : b=3 ∨ b=4 := by unfold b;omega
  have hbF : matchingBudget F=b+2 := by unfold b;omega
  let J := F.erase 3
  have hF : F.Perm (3::J) := List.perm_cons_erase h₃
  have hh := perm_total hF
  rw [List.sum_cons] at hh
  obtain ⟨h₀',ho,_⟩ := perm_parameters hF
  rw [matchingBudget] at h₀'
  rw [oddCount] at ho
  have hb' : matchingBudget J=b+1 := by omega
  have hk : J.sum=2*b+4 := by have := sum_eq_twice_budget_add_oddCount J;omega
  have hj : 2∈J := (List.mem_cons.mp (hF.mem_iff.mp h₂)).resolve_left (by decide)
  have hm : IsMixed J := ⟨fun _ hi => h.1 _ (hF.mem_iff.mpr (by simp [hi])),
    count_odd_pos.mp (by omega),⟨2,hj,by decide⟩⟩
  have hu : ∀ t,J.sum≤t → t<n → antiRamsey t J=mixedValue t J :=
    fun _ ht _ => twoOddWithPair hm hj (by omega) ht
  by_cases hsmall : b=3 ∧ n≤15 ∨ b=4 ∧ n≤18
  · have ⟨hc,_⟩ := pairValueCost (K₀:=mixedValue n (3::J)+1) hj hb' (Nat.le_refl _) (by omega)
    rw [perm_ar hF hn,perm_value hF]
    apply pairRestoreAt hm hj hu (by omega) hb' (by omega) (by omega) (by omega : 6≤b+3)
      (by omega) (by omega) (by omega)
    have hη : bonus J≤1 := by unfold bonus;split <;> omega
    rcases hsmall with ⟨hb,h⟩|⟨hb,h⟩ <;> rw [hb] at hk ⊢ <;> rw [hk] at hc ⊢ <;>
      simp [splitValue,chooseTwo] at hc ⊢ <;> omega
  apply Nat.le_antisymm _ (classification_lower _ _ h hn)
  apply arBound.mpr
  intro c hno
  apply Nat.le_of_not_gt;intro hc
  obtain ⟨G,L,hG,hm',hl⟩ := fewFold h h₂ (by omega) hs hq hbF hb (by omega) hc hno
  obtain ⟨x,hx⟩ := cardPos (S:=L) (by omega)
  have hP := solePrice hG hno x
  have hC : card (soleNeighbors c G x)≤deg G x :=
    cardMono (show inside (soleNeighbors c G x) (neighbors G x) from fun _ h => h.1)
  have hL := hl x hx
  rw [ih _ (by omega) (by omega),mixedValue_general (.inr (by omega : F.sum<n-1))] at hP
  rw [mixedValue_general (.inr hs)] at hc
  have h₁ : n≤19 ∧ (b=3 → n≤17) := by
    have ho : F.contains 2=true := List.contains_iff_mem.mpr h₂
    rw [hbF,ho,ite_eq_left rfl,Nat.add_sub_cancel,show F.sum-2-1=2*b+4 by omega] at hP hc
    rcases hb with hb|hb <;> rw [hb] at hc hP hL <;> simp [splitValue,chooseTwo] at hc hP <;> omega
  obtain ⟨m,hm,φ,hφ,hP⟩ := trimPalette hG hl (by omega : n-(J.sum+5)≤card L)
  rw [show n-(J.sum+5)=n-m by omega] at hP
  rw [←mixedValue_general (.inr hs)] at hc
  exact clippedRestore hj hF hu hb hk hb' (by omega) (by omega) hc hφ hP hno

/-- Restoration at any matching budget and number of odd components.
Only the smaller forest left by deleting the triple is used. -/
theorem restoreAtEdge (hj : IsMixed J) (h₂ : 2∈J)
    (hh : ∀ u,J.sum≤u → u<n → antiRamsey u J=mixedValue u J)
    (hn : (3::J).sum≤n) :
    antiRamsey n (3::J)=mixedValue n (3::J) := by
  have := count_odd_pos.mpr hj.2.1
  by_cases h : oddCount J=1
  · exact twoOddWithPair (prependTriple hj) (by simp [h₂]) (by simp [oddCount,h]) hn
  by_cases hb : oddCount J=2 ∧ matchingBudget J≤5
  · exact smallThirdTriple (prependTriple hj) (by simp [h₂]) (by simp)
      (by rw [oddCount];omega) (by rw [matchingBudget];omega) hn
  exact restoreWithPair hj h₂ hh hn (by omega)

theorem pairInduction {n : Nat} {F : List Nat} (h : IsMixed F) (h₂ : 2∈F)
    (base : ∀ J, IsMixed J → 2∈J → 3∉J → oddCount J=longer F →
      oddCount J+matchingBudget F=oddCount F+matchingBudget J →
      ∀ u,J.sum≤u → antiRamsey u J=mixedValue u J)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases h₃ : 3∈F
  · let J := F.erase 3
    have hp : F.Perm (3::J) := List.perm_cons_erase h₃
    have ⟨he,ho,_⟩ := perm_parameters hp
    simp only [matchingBudget,oddCount] at he ho
    have hk : 2∈J := (List.mem_cons.mp (hp.mem_iff.mp h₂)).resolve_left (by decide)
    have hu : longer F=longer J := by simp [perm_longer hp,longer]
    have hm := perm_total hp
    rw [List.sum_cons] at hm
    by_cases hj : oddCount J=0
    · exact oneOddWithPair h (by omega) h₂ hn
    have ht : IsMixed J := ⟨fun i hi => h.1 _ (hp.mem_iff.mpr (by simp [hi])),
      count_odd_pos.mp (by omega),⟨2,hk,by decide⟩⟩
    rw [perm_ar hp hn,perm_value hp]
    apply restoreAtEdge ht hk _ (by rw [List.sum_cons];omega)
    intro u hju _
    exact pairInduction ht hk (fun K hK h2 h3 h1 h2' =>
      base K hK h2 h3 (by omega) (by omega)) hju
  exact base F h h₂ h₃ (longer_eq h₃).symm rfl _ hn
termination_by F.length
decreasing_by change J.length<F.length;rw [hp.length_eq,List.length_cons];omega

theorem atMostTwoLongWithPair (h : IsMixed F) (h₂ : 2∈F) (hl : longer F≤2)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply pairInduction h h₂ _ hn
  intro J hj h₂ _ ho _ u hu
  have := count_odd_pos.mpr hj.2.1
  by_cases he : oddCount J=1
  · exact oneOddWithPair hj he h₂ hu
  exact twoOddWithPair hj h₂ (by omega) hu

theorem Critical.boundaryTriple (h : Critical F n) (h₂ : 2∈F) (h₃ : 3∈F) : False := by
  obtain ⟨_,hf⟩ := h.edgeAtLeastThree h₂
  obtain ⟨_,hq,_,hb⟩ := hf.resolve_left (fun h' => h'.1 h₃)
  exact h.fails (smallThirdTriple h.mixed h₂ h₃ hq hb h.fits)

theorem Critical.foldedCore (h : Critical F n) (h₂ : 2∈F) :
    5≤oddCount F ∧ 3∉F ∧
    ∃ c : Coloring n, ∃ q b η w R u v, LongFold c F q b η w R u v := by
  have ht := fun h₃ => h.boundaryTriple h₂ h₃
  exact ⟨h.largePair h₂ ht,ht,h.longFold h₂ ht⟩

end
end MixedForest
