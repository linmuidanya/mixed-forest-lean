import MixedForest.Short
import MixedForest.Spanning

/-!
# Terminal forests and induction for large hosts
The even terminal can be a single even path, including the four-vertex path.
A single two-vertex path has a different matching budget and is kept separate.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}


def bonus (F : List Nat) := if evenCount F = 1 then 1 else 0
def TailBound (F : List Nat) : Prop :=
  ∀ n, far F.sum n → antiRamsey n F < splitValue n (matchingBudget F - 2) + (2 + bonus F)

theorem farStrict {t : Nat} (h : far t n) (ht : 1 ≤ t) : t < n := by
  unfold far at h
  rw [Nat.mul_assoc] at h
  have := Nat.le_mul_of_pos_left t ht
  omega

theorem farCap {t b k : Nat} (h : far t n) (hb : 1 ≤ b) (hb' : b ≤ t) (ht : 1 ≤ t) (hk : k ≤ t) :
    chooseTwo k ≤ splitValue n b := by
  have he := chooseMonotone hk
  have hq := twiceChoose t
  have hn := farStrict h ht
  have hx := splitMono hb (by omega : b ≤ n)
  have hl : splitValue n 1 = n - 1 := by simp [splitValue,chooseTwo]
  unfold far at h
  rw [Nat.mul_assoc] at h
  omega


theorem evenLinear {m : Nat} (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    L m n = splitValue n (m-2) + 1 := by
  have hr := splitExact (n:=n) (b:=m-2) (by omega)
  rw [show m-2+1=m-1 by omega] at hr
  unfold L
  omega

theorem evenSingleTail {m : Nat} (hm : 2 ≤ m) (hf : far (2*m) n) :
    antiRamsey n [2*m] < splitValue n (m-2) + 3 := by
  have hn := farStrict hf (by omega)
  by_cases he : m = 2
  · subst m
    exact Nat.lt_of_le_of_lt (shortFour (by omega)) (by omega)
  have hc := farCap hf (b:=m-2) (k:=2*m-2) (by omega) (by omega) (by omega) (by omega)
  rw [yuanEvenPath (by omega) (by omega),evenLinear hm (by omega)]
  unfold C
  omega

theorem evenManyTail (he : IsEvenLinearForest F)
    (hs : F.sum = 2*m) (hm : 2 ≤ m) (hf : far (2*m) n) :
    antiRamsey n F < splitValue n (m-2) + 2 := by
  have hn := farStrict hf (by omega)
  rw [antiRamsey_even_linear_forest n m F he hs (by omega)]
  by_cases hm' : m = 2
  · have h2 : 2 ∈ F := by
      apply Classical.byContradiction
      intro hn'
      have := sumLower (F:=F) (k:=3) (by
        intro a ha
        have := he.2 a ha
        have : a ≠ 2 := fun h => hn' (h ▸ ha)
        omega)
      have := he.1
      omega
    simp [h2,hm',matchingValue,show n ≠ 4 by omega]
  have hc := farCap hf (b:=m-2) (k:=2*m-2) (by omega) (by omega) (by omega) (by omega)
  have hk := farCap hf (b:=m-2) (k:=2*m-3) (by omega) (by omega) (by omega) (by omega)
  simp only [matchingValue,hm',show n ≠ 2*m by omega,ite_false,evenLinear (n:=n) hm (by omega),K,C]
  split <;> omega

theorem evenTail (hs : ∀ i ∈ F, 2 ≤ i) (ho : oddCount F = 0)
    (hm : 2 ≤ matchingBudget F) : TailBound F := by
  have ht := sum_eq_twice_budget_add_oddCount F
  have hq : F.sum = 2 * matchingBudget F := by omega
  intro n hf
  rw [hq] at hf
  by_cases h : 2 ≤ F.length
  · have he : IsEvenLinearForest F := by
      refine ⟨h,fun i hi => ⟨hs i hi,?_⟩⟩
      have : i%2 ≠ 1 := fun h => Nat.ne_of_gt (count_odd_pos.mpr ⟨i,hi,h⟩) ho
      omega
    have := evenManyTail he hq hm hf
    omega
  have h1 : F.length = 1 := by
    have hn : F ≠ [] := fun h => by subst F;simp at hq;omega
    have := List.length_pos_iff.mpr hn
    omega
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp h1
  have hb : bonus F = 1 := by
    have he : evenCount F = 1 := by have := count_components F;omega
    simp [bonus,he]
  have he : F = [2 * matchingBudget F] := by
    rw [←hq,hk];simp
  have hu := evenSingleTail hm hf
  rw [←he] at hu
  rw [hb]
  exact hu

theorem tail_perm (hp : F.Perm J) (h : TailBound F) : TailBound J := by
  intro n hf
  have h1 := perm_total hp
  rw [← h1] at hf
  obtain ⟨hm,_,he⟩ := perm_parameters hp
  have ht := h n hf
  have hpos : F.sum ≤ n := by
    by_cases hf0 : F.sum = 0
    · omega
    exact Nat.le_of_lt (farStrict hf (by omega))
  rw [perm_ar hp hpos,hm,bonus,he] at ht
  exact ht

theorem attachOdd {a : Nat} (ha : 1 ≤ a) (hb : ∀ i ∈ J, 2 ≤ i)
    (he : 0 < evenCount J) (hm : 2 ≤ matchingBudget J)
    (hp : TailBound J) : TailBound ((2*a+1)::J) := by
  let g := matchingBudget J - 2
  have ho : 2*g+4 ≤ J.sum := by
    have := sum_eq_twice_budget_add_oddCount J
    unfold g;omega
  have hl : J.sum ≤ 3*g+5 := by
    have := sum_eq_twice_budget_add_oddCount J
    have := budget_length hb
    have := count_components J
    unfold g;omega
  intro n hn
  rw [List.sum_cons] at hn
  have hs : Scale a g J.sum n := ⟨ha,ho,hl,hn⟩
  have ht := addOddFar (c₀:=2+bonus J) hs (by omega) hp
  have h1 : (matchingBudget ((2*a+1)::J)) - 2 = a+g := by
    rw [matchingBudget];unfold g;omega
  have h2 : bonus ((2*a+1)::J) = bonus J := by
    have he' : evenCount ((2*a+1)::J) = evenCount J := by rw [evenCount];omega
    simp [bonus,he']
  rwa [h1,h2]

theorem classifyTail (h : IsMixed F) (hF : TailBound F) (hf : far F.sum n) :
    antiRamsey n F = mixedValue n F := by
  have hn := farStrict hf (show 1 ≤ F.sum by have := h.sizes;omega)
  refine Nat.le_antisymm ?_ (classification_lower n F h (by omega))
  rw [mixedValue_general (.inr hn)]
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have := hF n hf
  unfold bonus at this
  omega

/-- The even part has matching number at least two. -/
def Substantial (F : List Nat) :=
  2 ≤ evenCount F ∨ ∃ i ∈ F, i % 2 = 0 ∧ 4 ≤ i

theorem Substantial.hasBudget (h : Substantial F) (h0 : ∀ i ∈ F, 2 ≤ i) :
    2 ≤ matchingBudget F := by
  rcases h with h|⟨i,hi,_,hl⟩
  · have := count_components F;have := budget_length h0;omega
  have ht := (perm_parameters (List.perm_cons_erase hi)).1
  rw [matchingBudget] at ht
  omega

theorem substantialTail (h : Substantial F) (h0 : ∀ i ∈ F, 2 ≤ i) :
    TailBound F := by
  generalize hq : oddCount F = q
  induction q generalizing F with
  | zero => exact evenTail h0 hq (h.hasBudget h0)
  | succ q ih =>
    obtain ⟨k,hk,ho⟩ := count_odd_pos.mp (show 0 < oddCount F by omega)
    have hp := List.perm_cons_erase hk
    let J := F.erase k
    obtain ⟨_,he,he'⟩ := perm_parameters hp
    rw [oddCount,ho] at he
    rw [evenCount,ho] at he'
    have hJ : Substantial J := by
      rcases h with h|⟨i,hi,h2,h4⟩
      · exact .inl (by unfold J;omega)
      have hi' : i ≠ k := by omega
      exact .inr ⟨i,(List.mem_cons.mp (hp.mem_iff.mp hi)).resolve_left hi',h2,h4⟩
    have hB : ∀ i ∈ J, 2 ≤ i := fun _ hi => h0 _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hi))
    have ht := ih hJ hB (by unfold J;omega)
    have hE : 0 < evenCount J := by
      rcases hJ with h|⟨i,hi,h2,_⟩
      · omega
      exact count_even_pos.mpr ⟨i,hi,h2⟩
    apply tail_perm hp.symm
    have hk' := h0 _ hk
    have hA := attachOdd (a:=k/2) (by omega) hB hE (hJ.hasBudget hB) ht
    rwa [show 2*(k/2)+1 = k by omega] at hA

theorem farSubstantial (h : IsMixed F) (hr : Substantial F) (hf : far F.sum n) :
    antiRamsey n F = mixedValue n F :=
  classifyTail h (substantialTail hr h.1) hf

end
end MixedForest
