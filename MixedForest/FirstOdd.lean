import MixedForest.TwoOutsideClique

/-! # One longer odd path and arbitrary even components -/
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


/-- The reduction leaves only a tight internal cycle, after deleting all actual
triples and before the first strictly post-transition host. -/
theorem noPairFromWindow (h : IsMixed F) (h₂ : 2∉F)
    (complete : ∀ {u J} {c : Coloring u} {b η 𝒯 G C},
      ShortWindow c J (longer F) b η 𝒯 G C → False)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply reduceTriples h h₂ _ hn
  intro J hj h₂' h₃' ho v hv
  apply noPairPropagation hj h₂' h₃' _ hv
  intro u hu hb
  refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ hj hu)
  intro c hc
  apply Nat.le_of_not_gt;intro hx
  have hh : NoPairCase c J (longer F) (matchingBudget J-2) (soleExtra J) :=
    ⟨hj,hu,by
      intro i hi
      have := hj.1 i hi
      have : i≠2 := fun he => h₂' (he ▸ hi)
      have : i≠3 := fun he => h₃' (he ▸ hi)
      omega,ho,(Nat.sub_add_cancel hj.sizes.1).symm,rfl,hb,hc,hx⟩
  have := hh.params
  obtain ⟨𝒯,G,hi,hf⟩ := tightChoice c (by omega)
  obtain ⟨C,hl⟩ := hh.hasCycleInternal hi hf
  exact complete (hh.window hi hf hl)

/-- A sole longer odd path needs only the three-vertex exterior analysis.
There is no restriction on the orders or number of even components here. -/
theorem noPairAtMostOneLong (h : IsMixed F) (h₂ : 2∉F) (hm : longer F≤1)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply noPairFromWindow h h₂ _ hn
  intro u J c b η 𝒯 G C hw
  have := hw.toNoPairCase.params
  have hl := hw.lower;have hu := hw.upper
  obtain ⟨P,x,f,p,w,μ,hp⟩ := hw.getThird (by omega)
  rw [show longer F=1 by omega] at hp
  exact hp.oneImpossible

/-- Every mixed linear forest with exactly one odd component, including
one or more literal edge components and the spanning exceptional case. -/
theorem oneOddClassification (h : IsMixed F) (hq : oddCount F=1) (hn : F.sum≤n) :
    antiRamsey n F=mixedValue n F := by
  by_cases h₂ : 2∈F
  · exact oneOddWithPair h hq h₂ hn
  apply noPairAtMostOneLong h h₂ _ hn
  suffices ∀ L, longer L≤oddCount L by have := this F;omega
  intro L
  induction L with
  | nil => simp [longer,oddCount]
  | cons i L ih => simp only [longer,oddCount];split <;> omega

theorem Critical.atLeastTwoLong (h : Critical F n) (h₂ : 2∉F) : 2≤longer F := by
  apply Nat.le_of_not_gt;intro hl
  have := noPairAtMostOneLong h.mixed h₂ (by omega) h.fits
  obtain ⟨c,hc,hu⟩ := h.exampleColor
  have := arBound.mp (Nat.le_of_eq this) c hc
  omega

end
end MixedForest
