import MixedForest.OddSavings

/-! # The exact-cycle exclusion in the full unbounded odd-count range -/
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


theorem oddEvenBudget (h : atLeastFour F)
    (ho : ∀ i∈F, i%2=1 → 2*a+1≤i) (he : ∀ i∈F, i%2=0 → 2*d≤i) :
    a*oddCount F+d*evenCount F≤matchingBudget F := by
  induction F with
  | nil => simp [evenCount,oddCount,matchingBudget]
  | cons i F ih =>
    have hi := ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))
      (fun _ hi => ho _ (List.mem_cons_of_mem _ hi))
      (fun _ hi => he _ (List.mem_cons_of_mem _ hi))
    specialize ho i (by simp);specialize he i (by simp)
    rw [evenCount,oddCount,matchingBudget,Nat.mul_add,Nat.mul_add]
    rcases show i%2=0 ∨ i%2=1 by omega with h₀|h₀
    · simp only [h₀,Nat.mul_zero,show 1-0=1 by rfl,Nat.mul_one];omega
    · simp only [h₀,Nat.mul_one,Nat.sub_self,Nat.mul_zero];omega

theorem NoPairCase.sparseFives (h : NoPairCase c F q b η) (hf : 5∉F) :
    3*q≤b ∧ (b≤3*q → 4∈F ∧ 7∈F) := by
  have h₀ := count_even_pos.mpr h.mixed.2.2
  have h₁ : ∀ i∈F, i%2=1 → 2*3+1≤i := by
    intro i hi h';have := h.sizes i hi;have : i≠5 := by grind
    omega
  have h₂ : ∀ i∈F, i%2=0 → 2*2≤i := fun _ hi _ => h.sizes _ hi
  have hh := oddEvenBudget h.sizes h₁ h₂
  have := h.odds
  have := h.budget
  have := h.params.1
  refine ⟨by omega,fun hb => ⟨?_,?_⟩⟩
  · apply Classical.byContradiction;intro he
    have := oddEvenBudget h.sizes h₁ (d:=3) (by
      intro i hi hm;have := h.sizes i hi;have : i≠4 := by grind
      omega)
    omega
  · apply Classical.byContradiction;intro ho
    have := oddEvenBudget h.sizes (a:=4) (by
      intro i hi hm;have := h₁ i hi hm;have : i≠7 := by grind
      omega) h₂
    omega

theorem fourSevenQuad (hf : 4∈F) (hg : 7∈F) (hl : 7<F.sum) :
    Quadruple F 1 4 5 := by
  have h₁ : Unusable F 1 := ⟨[],F,.refl _,.inr (.inr rfl)⟩
  have hh : F.Perm ([4]++F.erase 4) := List.perm_cons_erase hf
  have hj : F.Perm ([7]++F.erase 7) := List.perm_cons_erase hg
  have h₃ : Unusable F 3 := ⟨_,_,hh,.inr (.inl rfl)⟩
  have h₄ : Unusable F 4 := ⟨_,_,hj,.inl rfl⟩
  have h₅ : Unusable F 5 := ⟨_,_,hh,.inr (.inr rfl)⟩
  exact ⟨⟨by decide,by decide,by decide,hl⟩,h₁,h₄,h₅,h₃,h₄,h₁⟩

theorem RimCase.sevenUp (h : RimCase c F q b η G C x f p w μ E) (hq : 7≤q) : False := by
  obtain ⟨h₀,hb,he,hl,_⟩ := h.toNoPairCase.params
  by_cases hf : 5∈F
  · have hq' := fiveQuad hf (by omega)
    by_cases hu : 9≤q ∨ 2*q+1≤b
    · exact h.excludeQuad (by omega) (wideRim h₀ hb he (by omega)) hq'
    rcases show q=7 ∧ b=14 ∨ q=8 ∧ b=16 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · by_cases hh : 10≤p
      · exact h.sevenHigh hq' hh
      · exact h.sevenLow (by omega) hq'.one
    · exact h.eightException hq'
  obtain ⟨ht,hd⟩ := h.toNoPairCase.sparseFives hf
  by_cases hw : 8≤q ∨ 3*q+1≤b
  · exact h.wideElimination (by omega) (by omega)
  obtain ⟨h₁,h₂⟩ := hd (by omega)
  exact h.excludeQuad (by omega) (wideRim h₀ hb he (by omega)) (fourSevenQuad h₁ h₂ (by omega))

/-- In a no-edge, no-triple counterexample with at least seven odd components
the full integer transition reduces to strictly shorter internal cycles.
No assumption on the number of even paths is necessary. -/
theorem NoPairCase.shorter (a₀ : NoPairCase c F q b η) (hi : internalRep c 𝒯 G)
    (hf : crossCount c 𝒯+1≤𝒯.length) (hc : longestCycle G (allV n) C)
    (hr : 7≤q ∨ 2≤q ∧ 3*q+6≤b) :
    2*b+2≤C.length ∧ C.length≤2*b+q+1 := by
  have h := a₀.corridor hi hf hc
  refine ⟨h.1,?_⟩
  apply Nat.le_of_not_gt;intro hu
  obtain ⟨P,x,f,p,w,μ,E,hP⟩ := a₀.exact hi hf hc (by omega)
  rcases hr with hh|⟨hh,hb⟩
  · exact hP.sevenUp hh
  · exact hP.wideElimination hh (.inl hb)

end
end MixedForest
