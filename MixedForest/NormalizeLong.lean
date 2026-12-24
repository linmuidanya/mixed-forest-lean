import MixedForest.TableRule

/-! # Retaining all long odd components under even normalization -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

theorem noPairReduced (h : IsMixed F) (h₂ : 2∉F)
    (complete : ∀ {u J} {c : Coloring u} {b η 𝒯 G C},
      evenCount J≤2 → ShortWindow c J (longer F) b η 𝒯 G C → False)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply reduceTriples h h₂ _ hn
  intro J hj h₂' h₃' ho v hv
  have direct : ∀ K, IsMixed K → 2∉K → 3∉K → oddCount K=longer F →
      evenCount K≤2 → K.sum≤v → antiRamsey v K=mixedValue v K := by
    intro K hk hk₂ hk₃ hko hke hkv
    apply noPairPropagation hk hk₂ hk₃ _ hkv
    intro u hu hb
    refine Nat.le_antisymm (arBound.mpr ?_) (classification_lower _ _ hk hu)
    intro c hc
    apply Nat.le_of_not_gt;intro hx
    have hh : NoPairCase c K (longer F) (matchingBudget K-2) (soleExtra K) :=
      ⟨hk,hu,by
        intro i hi
        have := hk.1 i hi
        have : i≠2 := fun he => hk₂ (he ▸ hi)
        have : i≠3 := fun he => hk₃ (he ▸ hi)
        omega,hko,(Nat.sub_add_cancel hk.sizes.1).symm,rfl,hb,hc,hx⟩
    have := hh.params
    obtain ⟨𝒯,G,hi,hf⟩ := tightChoice c (by omega)
    obtain ⟨C,hl⟩ := hh.hasCycleInternal hi hf
    exact complete hke (hh.window hi hf hl)
  by_cases he : evenCount J≤2
  · exact direct J hj h₂' h₃' ho he hv
  have hl : atLeastFour J := by
    intro i hi
    have := hj.1 _ hi
    have : i≠2 := fun he => h₂' (he ▸ hi)
    have : i≠3 := fun he => h₃' (he ▸ hi)
    omega
  obtain ⟨E,O,hp,heven,hodd,_,hol,_⟩ := splitParity J
  have hle : 3≤E.length := by
    have := count_components J
    have h := hp.length_eq
    rw [List.length_append] at h
    omega
  obtain _|⟨a,E⟩ := E
  · simp at hle
  let K := a::E.sum::O
  have hx : 4≤E.sum := by
    obtain _|⟨a',E'⟩ := E
    · simp at hle
    rw [List.sum_cons];exact Nat.le_trans (hl a' (hp.mem_iff.mpr (by simp))) (Nat.le_add_right _ _)
  have hk : atLeastFour K := by
    intro i hi; simp only [K,List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact hl _ (hp.mem_iff.mpr (by simp))
    · exact hx
    · exact hl _ (hp.mem_iff.mpr (by simp [hi]))
  have mk : IsMixed K ∧ oddCount K=oddCount J ∧ evenCount K=2 := by
    have ha := heven a (by simp)
    have ha' : E.sum%2=0 := by
      suffices ∀ M : List Nat, (∀ i∈M,i%2=0) → M.sum%2=0 from
        this E (fun i hi => heven i (by simp [hi]))
      intro M;induction M with
      | nil => simp
      | cons i M ih =>
        intro hh
        have := hh i (by simp)
        have := ih (fun j hj => hh _ (by simp [hj]))
        rw [List.sum_cons];omega
    have oo : oddCount O=O.length := by
      suffices ∀ M : List Nat, (∀ i∈M,i%2=1) → oddCount M=M.length from this O hodd
      intro M;induction M with
      | nil => simp [oddCount]
      | cons i M ih =>
        intro hh;rw [oddCount,hh i (by simp),ih (fun j hj => hh _ (by simp [hj])),List.length_cons];omega
    have hok : oddCount K=oddCount J := by
      unfold K;rw [oddCount,oddCount,ha,ha',oo];omega
    have hek : evenCount K=2 := by
      have := count_components K
      have : K.length=O.length+2 := rfl
      omega
    exact ⟨⟨fun i hi => by have := hk i hi;omega,
      count_odd_pos.mp (hok.symm ▸ count_odd_pos.mpr hj.2.1),
      count_even_pos.mp (by omega)⟩,hok,hek⟩
  have hks : K.sum=J.sum := by rw [perm_total hp];simp [K]
  have hk₂ : 2∉K := fun hi => by have := hk _ hi;omega
  have hk₃ : 3∉K := fun hi => by have := hk _ hi;omega
  have hc : contained J K := by
    let blocks := [a]::E::(O.map fun i => [i])
    have hf : blocks.flatten=(a::E)++O := by
      simp only [blocks,List.flatten_cons,(singleBlocks O).1];rfl
    have hm : blocks.map List.sum=K := by
      simp only [blocks,List.map_cons,(singleBlocks O).2];simp [K]
    rw [←hm]
    apply cutGroups
    rwa [hf]
  have hkb : matchingBudget J=matchingBudget K := by
    have := sum_eq_twice_budget_add_oddCount J
    have := sum_eq_twice_budget_add_oddCount K
    have := mk.2.1
    omega
  have hvk : K.sum≤v := hks ▸ hv
  have hx' : mixedValue v K=mixedValue v J := by
    rw [mixedValue_general (.inl hk₂),mixedValue_general (.inl h₂'),hks,hkb,mk.2.2]
    simp [hk₂,h₂',show evenCount J≠1 by omega]
  exact Nat.le_antisymm
    (Nat.le_trans (monotoneAR hc hvk) (Nat.le_of_eq
      ((direct K mk.1 hk₂ hk₃ (mk.2.1.trans ho) (Nat.le_of_eq mk.2.2) hvk).trans hx')))
    (classification_lower v J hj hv)

end
end MixedForest
