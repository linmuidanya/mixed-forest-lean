import MixedForest.Layout

/-! # A second Hall charge from the distinct endpoint slots -/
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

theorem sendCard (I : VSet n) (f : Fin n → Fin n) : card (forward f I)≤card I := by
  have hh := lenSubset (l:=roster (forward f I)) (r:=(roster I).map f) (rosterNd _)
    (by intro i hi;obtain ⟨j,hj,rfl⟩ := inRoster.mp hi; exact List.mem_map.mpr ⟨j,inRoster.mpr hj,rfl⟩)
  rwa [List.length_map,rosterLen,rosterLen] at hh

theorem soloCount (A : VSet n) (h : inside L I) (f : Fin n → Fin n) :
    card (solo A I f)+card L ≤ card I + card (solo A L f) := by
  let g : Fin n→Fin n := fun i => if A i then i else f i
  have hh : inside (solo A I f) (unionV (solo A L f) (forward g (diffV I L))) := by
    rintro x ⟨i,hi,hx⟩
    by_cases h' : L i
    · exact .inl ⟨i,h',hx⟩
    refine .inr ⟨i,⟨hi,h'⟩,?_⟩
    rcases hx with ⟨rfl,hg,_⟩ | ⟨rfl,hg,_⟩ <;> simp [g,hg]
  have := Nat.le_trans (cardMono hh) (cardUnionCap ..)
  have := sendCard (diffV I L) g
  have := cardSubtract h
  omega

theorem soloLoss (ha : apart A S)
    (hh : card (hallChoices (slot G A S f) L)<card L) :
    card (solo A L f)*(card S+1-card L)≤holes G A S := by
  let Y := hallChoices (slot G A S f) L
  have hh' : inside (solo A L f) A := by
    rintro _ ⟨i,_,⟨rfl,h,_⟩|⟨rfl,_,h⟩⟩ <;> exact h
  apply Nat.le_trans _ (holesMono G ha hh' (diff_in S Y))
  have hz : noCross G (solo A L f) (diffV S Y) := by
    rintro x y ⟨i,hi,hx⟩ hy he
    apply hy.2
    refine ⟨i,hi,hy.1,?_⟩
    rcases hx with ⟨rfl,_,h⟩|⟨rfl,h,_⟩ <;> grind
  have ht := holesTotal G (show apart (solo A L f) (diffV S Y)
    from fun i hi h => ha _ (hh' _ hi) h.1)
  rw [hz.zero,Nat.add_zero] at ht
  rw [ht]
  apply Nat.mul_le_mul_left
  change card Y<card L at hh
  have := cardAfter S Y
  omega

def requiredMisses (m sz k j : Nat) :=
  max ((j+1)/2) (j+k-sz)*(m+1-j)

def RowTest (D m sz k t ℓ : Nat) :=
  ∀ j, 1≤j → j≤sz →
    (t<j ∨ (ℓ<j ∧ j+k≤sz)) → D<requiredMisses m sz k j

theorem Layout.cost (h : Layout G A S U W Z K F m k I f) (ha : apart A S)
    (hi : inside L I) (hh : card (hallChoices (slot G A S f) L)<card L) :
    requiredMisses (card S) m k (card L)≤holes G A S := by
  have hx := soloLoss ha hh
  have hy := slotLoss ha h.inj hi hh
  have hl := soloCount A hi f
  have := h.singles;have := h.count
  unfold requiredMisses
  rw [Nat.max_def]
  split
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hx
  exact hy

theorem slotEnough (ha : ∀ i,A i → t≤card (into G S i))
    (he : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → ℓ≤card (shared G S i j))
    (hi : inside L I) (hp : ∀ i,I i → i≠f i ∧ (A i ∨ A (f i)))
    (hb : card (hallChoices (slot G A S f) L)<card L)
    (hs : card L≤t) :
    (∀ i,L i → A i ∧ A (f i)) ∧
    (card L≤ℓ → inside L (central A U I f)) := by
  have small (i) (h : L i) : card (slot G A S f i)<card L :=
    Nat.lt_of_le_of_lt (cardMono (fun y hy => ⟨i,h,hy⟩)) hb
  have h₂ (i) (h : L i) : A i ∧ A (f i) := by
    have h₁ := hp i (hi _ h)
    have h₃ := small i h
    constructor
    · apply Classical.byContradiction;intro hn
      have := ha _ (h₁.2.resolve_left hn)
      have := cardMono (show inside (into G S (f i)) (slot G A S f i)
        from fun y hy => ⟨hy.1,fun h => (hn h).elim,fun _ => hy.2⟩)
      omega
    apply Classical.byContradiction;intro hn
    have := ha _ (h₁.2.resolve_right hn)
    have := cardMono (show inside (into G S i) (slot G A S f i)
      from fun y hy => ⟨hy.1,fun _ => hy.2,fun h => (hn h).elim⟩)
    omega
  refine ⟨h₂,?_⟩
  intro hl i h
  obtain ⟨h₃,h₄⟩ := h₂ i h
  refine ⟨hi i h,h₃,h₄,?_⟩
  apply Classical.byContradiction;intro hn
  have := he i (f i) h₃ h₄ (hp i (hi i h)).1 (fun h => hn (.inl h)) (fun h => hn (.inr h))
  have := cardMono (show inside (shared G S i (f i)) (slot G A S f i)
    from fun y hy => ⟨hy.1.1,fun _ => hy.1.2,fun _ => hy.2.2⟩)
  have := small i h
  omega


/-- The provisional rows certify Hall only for families containing
exclusively central links. All of these rows are free in the final assignment. -/
theorem Planned.conclude (h : Planned G A S U W Z K F m k) (hs : apart A S)
    (hw : inside W S) (hn : 0<n) (ha : ∀ i,A i → t≤card (into G S i))
    (he : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → ℓ≤card (shared G S i j))
    (price : RowTest (holes G A S) (card S) m k t ℓ) : copyIn G F := by
  obtain ⟨I,f,hf⟩ := h
  obtain ⟨g,hg⟩ := hf.pins
  have hc := movePins hg hw
  have h₀ (L) (hi : inside L I) : card L≤card (hallChoices (slot G A S f) L) := by
    apply Nat.le_of_not_gt;intro hh
    have ht := hf.cost hs hi hh
    have h₁ := cardMono hi
    rw [hf.count] at h₁
    apply Nat.not_lt_of_ge ht
    apply price _ (by omega) h₁
    by_cases h₂ : t<card L
    · exact .inl h₂
    obtain ⟨h₃,h₄⟩ := slotEnough ha he hi hf.proper hh (by omega)
    right
    constructor
    · apply Nat.lt_of_not_ge;intro h'
      have hv := hc.shrink (fun _ h => h) (h₄ h')
      have h₅ : inside (forward g L) (hallChoices (slot G A S f) L) := by
        rintro _ ⟨i,hi,rfl⟩;exact ⟨i,hi,hv.2 _ hi⟩
      have h₆ := cardMono h₅
      rw [incomingSize hv.1] at h₆
      omega
    have hi' : card (solo A L f)=0 := by
      apply Nat.eq_zero_of_not_pos; intro h'
      obtain ⟨_,i,hi,hx⟩ := cardPos h'
      have := h₃ i hi
      grind
    have := soloCount A hi f
    have := hf.count
    have := hf.singles
    omega
  obtain ⟨y,hy,hg'⟩ := hallSubset ⟨0,hn⟩ _ I (slot G A S f) (Nat.le_refl _) h₀
  exact (hf.pack y ⟨hg',hy⟩).copy

end
end MixedForest
