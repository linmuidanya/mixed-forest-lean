import MixedForest.Regroup

/-! # An exact minimal-counterexample reduction for the two edge regimes -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


def Failure (F : List Nat) (n : Nat) : Prop :=
  IsMixed F ∧ F.sum≤n ∧ antiRamsey n F≠mixedValue n F

structure Critical (F : List Nat) (n : Nat) : Prop where
  mixed : IsMixed F
  fits : F.sum≤n
  fails : antiRamsey n F≠mixedValue n F
  host : ∀ {m J}, m<n → IsMixed J → J.sum≤m → antiRamsey m J=mixedValue m J
  order : ∀ {J}, J.sum<F.sum → IsMixed J → antiRamsey n J=mixedValue n J
  pieces : ∀ {J : List Nat}, J.sum=F.sum → J.length<F.length → IsMixed J →
    antiRamsey n J=mixedValue n J

theorem leastIndex (P : Nat → Prop) (z : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y<x → ¬P y := by
  obtain ⟨x,h⟩ := z
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h' : ∃ y, y<x ∧ P y
    · obtain ⟨y,hy,hp⟩ := h'
      exact ih y hy hp
    exact ⟨x,h,fun y hy hp => h' ⟨y,hy,hp⟩⟩

theorem criticalExists (h : ¬MixedClassification) : ∃ n F, Critical F n := by
  obtain ⟨n,⟨F,hn⟩,h₁⟩ := leastIndex (fun n => ∃ F, Failure F n) (by
    apply Classical.byContradiction
    intro hs
    apply h
    exact fun n F hf hn => Classical.byContradiction (fun hh => hs ⟨n,F,hf,hn,hh⟩))
  obtain ⟨N,⟨J,hJ,hj⟩,h₂⟩ := leastIndex (fun N => ∃ J : List Nat, J.sum=N ∧ Failure J n)
    ⟨_,F,rfl,hn⟩
  obtain ⟨l,⟨K,hl,hs,hk⟩,h₃⟩ := leastIndex
    (fun l => ∃ K : List Nat, K.length=l ∧ K.sum=N ∧ Failure K n) ⟨_,J,rfl,hJ,hj⟩
  subst l N
  refine ⟨n,K,hk.1,hk.2.1,hk.2.2,?_,?_,?_⟩
  · intro m M hm hj hf
    exact Classical.byContradiction (fun he => h₁ m hm ⟨M,hj,hf,he⟩)
  · intro M hm hj
    exact Classical.byContradiction (fun he => h₂ M.sum (by omega) ⟨M,rfl,hj,
      Nat.le_trans (Nat.le_of_lt hm) hk.2.1,he⟩)
  · intro M hm ht hj
    exact Classical.byContradiction (fun he => h₃ M.length ht ⟨M,rfl,by omega,hj,
      hm ▸ hk.2.1,he⟩)

theorem Critical.exampleColor (h : Critical F n) :
    ∃ c : Coloring n, ¬HasRainbowCopy c F ∧ mixedValue n F<UsesColors c := by
  apply Classical.byContradiction
  intro hx
  apply h.fails
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ h.mixed h.fits)
  exact fun d hd => Nat.le_of_not_gt (fun he => hx ⟨d,hd,he⟩)

theorem Critical.space (h : Critical F n) :
    F.sum<n ∧ 5*F.sum<4*n+initialPrice F ∧ n<64*F.sum*F.sum := by
  have hn := h.fits
  refine ⟨?_,Nat.lt_of_not_ge (fun hs => h.fails (initialClassification h.mixed hn hs)),
    Nat.lt_of_not_ge (fun hs => h.fails (largeHostClassification h.mixed hs))⟩
  exact Nat.lt_of_le_of_ne hn (fun hs => h.fails (hs ▸ spanningClassification h.mixed))

theorem Critical.twoEvens (h : Critical F n) : evenCount F≤2 := by
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨J,hj,hl,het,hs,ho,h₂,hc⟩ := reduceEvens h.mixed he
  have ht := h.pieces hs hl hj
  apply h.fails
  rw [regroupValue he het hs ho h₂ h.space.1] at ht
  exact Nat.le_antisymm (Nat.le_trans (monotoneAR hc (by rw [hs];exact h.fits)) (Nat.le_of_eq ht))
    (classification_lower _ _ h.mixed h.fits)

theorem Critical.long (h : Critical F n) : F.length<matchingBudget F := by
  have hh := matchedOrders h.mixed.1
  exact Nat.lt_of_le_of_ne hh.1
    (fun he => h.fails (shortClassification h.mixed (hh.2 he) h.fits))

theorem Critical.noEdge (h : Critical F n) (h₂ : 2∉F) : 3∉F ∧ inBand F n := by
  have h₃ : 3∉F := by
    intro he
    let J := F.erase 3
    have hp : F.Perm (3::J) := List.perm_cons_erase he
    obtain ⟨_,ho,het⟩ := perm_parameters hp
    simp only [oddCount,evenCount] at ho het
    have hn := h.fits
    have hs : F.sum=3+J.sum := perm_total hp
    have hh : 2∉J := fun hj => h₂ (hp.mem_iff.mpr (by simp [hj]))
    apply h.fails
    by_cases hj : oddCount J=0
    · apply allTriples h.mixed h₂ _ hn
      intro i hi hi'
      rcases List.mem_cons.mp (hp.mem_iff.mp hi) with hi|hi
      · exact hi
      · have := count_odd_pos.mpr ⟨i,hi,hi'⟩
        omega
    have ht : IsMixed J := ⟨fun i hi => h.mixed.1 _ (hp.mem_iff.mpr (by simp [hi])),
      count_odd_pos.mp (by omega),count_even_pos.mp
        (by have := count_even_pos.mpr h.mixed.2.2;omega)⟩
    rw [perm_ar hp hn,perm_value hp]
    exact restoreTriple ht hh (by omega) (h.host (by omega) ht (by omega))
      (h.host (by omega) ht (by omega))
  refine ⟨h₃,?_⟩
  apply Classical.byContradiction
  intro hb
  apply h.fails
  apply noPairPropagation h.mixed h₂ h₃ _ h.fits
  intro u hu hi
  apply h.host _ h.mixed hu
  apply Nat.lt_of_not_ge
  intro hn
  apply hb
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn 1)) _) (Nat.le_refl _)) hi


theorem Critical.pairBand (h : Critical F n) (h₂ : 2∈F)
    (ha : 3∉F ∨ oddCount F=2 ∧ 5≤matchingBudget F) : edgeBand F n := by
  apply Classical.byContradiction
  intro hb
  apply h.fails
  have hq : 2≤oddCount F := by
    have := count_odd_pos.mpr h.mixed.2.1
    exact Nat.le_of_not_gt (fun hl =>
      h.fails (oneOddWithPair h.mixed (by omega) h₂ h.fits))
  apply pairPropagation h.mixed h₂ ha hq _ h.space.1
  intro u hu hi
  apply h.host _ h.mixed (Nat.le_of_lt hu)
  apply Nat.lt_of_not_ge
  intro hn
  apply hb
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn 1)) _) (Nat.le_refl _)) hi

theorem Critical.withEdge (h : Critical F n) (h₂ : 2∈F) :
    2≤oddCount F ∧ ((3∉F ∧ edgeBand F n) ∨
      (3∈F ∧ ((oddCount F=2 ∧ 4≤matchingBudget F ∧ matchingBudget F≤8 ∧
        (matchingBudget F=4 ∨ edgeBand F n)) ∨
       (oddCount F=3 ∧ 5≤matchingBudget F ∧ matchingBudget F≤6)))) := by
  have hq : 2≤oddCount F := by
    have := count_odd_pos.mpr h.mixed.2.1
    exact Nat.le_of_not_gt (fun hl =>
      h.fails (oneOddWithPair h.mixed (by omega) h₂ h.fits))
  refine ⟨hq,?_⟩
  by_cases h₃ : 3∈F
  · right
    let J := F.erase 3
    have hp : F.Perm (3::J) := List.perm_cons_erase h₃
    have ⟨he,ho,_⟩ := perm_parameters hp
    simp only [matchingBudget,oddCount] at he ho
    have hk : 2∈J := (List.mem_cons.mp (hp.mem_iff.mp h₂)).resolve_left (by decide)
    have hj : IsMixed J := ⟨fun i hi => h.mixed.1 _ (hp.mem_iff.mpr (by simp [hi])),
      count_odd_pos.mp (by omega),⟨2,hk,by decide⟩⟩
    have hsmall : ¬(3≤oddCount J ∨ 8≤matchingBudget J ∨
        oddCount J=2 ∧ 6≤matchingBudget J) := by
      intro hb
      apply h.fails
      rw [perm_ar hp h.fits,perm_value hp]
      exact restoreWithPair hj hk (fun _ hf hl => h.host hl hj hf)
        (by rw [←perm_total hp];exact h.fits) hb
    have := count_components F
    have := count_even_pos.mpr h.mixed.2.2
    have := h.long
    refine ⟨h₃,?_⟩
    by_cases hh : oddCount F=2
    · left
      exact ⟨hh,by omega,by omega,or_iff_not_imp_left.mpr
        (fun hx => h.pairBand h₂ (.inr ⟨hh,by omega⟩))⟩
    exact .inr ⟨by omega,by omega,by omega⟩
  exact .inl ⟨h₃,h.pairBand h₂ (.inl h₃)⟩

/-- The reduction uses no unproved graph result. To finish the classification
it remains to exclude the explicit critical configurations. -/
theorem classification_iff_no_critical :
    MixedClassification ↔ ¬∃ n F, Critical F n := by
  constructor
  · rintro h ⟨n,F,hf⟩
    exact hf.fails (h n F hf.mixed hf.fits)
  exact fun h => Classical.byContradiction (fun he => h (criticalExists he))

end
end MixedForest
