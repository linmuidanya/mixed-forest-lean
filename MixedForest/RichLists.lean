import MixedForest.AlternatingMarks

/-! # Testing actual rows in the final Hall assignment -/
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

def rowNeed (m k j : Nat) := max ((j+1)/2) (j+k-m)

def Roomy (G : Graph n) (A S : VSet n) (m k : Nat) : Prop :=
  ∀ j,3≤j → j≤m → ∀ T : VSet n,card T<j →
    ∃ y,S y ∧ ¬T y ∧ card A<card (into G A y)+rowNeed m k j

theorem missingAtSlot (hf : distinctOn f I) (hi : inside U I)
    (hs : k≤card (solo A I f))
    (hy : diffV B (hallChoices (slot G A B f) U) y) :
    card (into G A y)+rowNeed (card I) k (card U)≤card A := by
  let D := diffV A (into G A y)
  have h₀ : inside (forward f (diffV U D)) D := by
    rintro _ ⟨i,hu,rfl⟩
    have hi₁ : A i → adj G i y := by
      intro hi'
      have hh : into G A y i := Classical.byContradiction fun h => hu.2 ⟨hi',h⟩
      exact adjSym hh.2
    have hj : ¬(A (f i) → adj G (f i) y) :=
      fun hj => hy.2 ⟨i,hu.1,hy.1,hi₁,hj⟩
    exact ⟨Classical.byContradiction fun h => hj (fun h' => (h h').elim),
      fun h => hj (fun _ => adjSym h.2)⟩
  have h₁ := cardMono h₀
  rw [incomingSize (fun i j hi' hj => hf i j (hi i hi'.1) (hi j hj.1))] at h₁
  have h₂ := cardAfter U D
  have h₃ := cardSubtract (show inside (into G A y) A from fun _ h => h.1)
  change card (into G A y)+card D=card A at h₃
  have h₄ : inside (solo A U f) D := by
    rintro a' ⟨i,hi',he⟩
    have hv : ¬slot G A B f i y := fun hv => hy.2 ⟨i,hi',hv⟩
    rcases he with ⟨rfl,h,h'⟩|⟨rfl,h',h⟩
    · exact ⟨h,fun h'' => hv ⟨hy.1,fun _ => adjSym h''.2,fun h => (h' h).elim⟩⟩
    exact ⟨h,fun h'' => hv ⟨hy.1,fun h => (h' h).elim,fun _ => adjSym h''.2⟩⟩
  have := cardMono h₄
  have := soloCount A hi f
  unfold rowNeed;omega

theorem Planned.byRows (h : Planned G A S U W Z K F m k)
    (hw : inside W S) (hn : 0<n) (ha : ∀ i,A i → 2≤card (into G S i))
    (he : ∀ i j,A i → A j → i≠j → ¬U i → ¬U j → 2≤card (shared G S i j))
    (hp : Roomy G A S m k) : copyIn G F := by
  obtain ⟨I,f,hf⟩ := h
  obtain ⟨g,hg⟩ := hf.pins
  have hc := movePins hg hw
  have h₀ (L) (hi : inside L I) : card L≤card (hallChoices (slot G A S f) L) := by
    apply Nat.le_of_not_gt;intro hh
    have h₁ := cardMono hi
    rw [hf.count] at h₁
    by_cases hl : 3≤card L
    · obtain ⟨y,hy,hn,hd⟩ := hp _ hl h₁ _ hh
      have ht := missingAtSlot hf.inj hi hf.singles (y:=y) (B:=S) ⟨hy,hn⟩
      rw [hf.count] at ht;omega
    obtain ⟨_,h₄⟩ := slotEnough ha he hi hf.proper hh (by omega)
    have hv := hc.shrink (fun _ h => h) (h₄ (by omega))
    have h₅ : inside (forward g L) (hallChoices (slot G A S f) L) := by
      rintro _ ⟨i,hi,rfl⟩;exact ⟨i,hi,hv.2 _ hi⟩
    have h₆ := cardMono h₅
    rw [incomingSize hv.1] at h₆
    omega
  obtain ⟨y,hy,hg'⟩ := hallSubset ⟨0,hn⟩ _ I (slot G A S f) (Nat.le_refl _) h₀
  exact (hf.pack y ⟨hg',hy⟩).copy


theorem Roomy.findTwo (ha : Roomy G A B (card A+q) (2*q))
    (hd : q+2≤card A) (h₁ : 4≤card A) (ht : card T≤3) :
    ∃ y, B y ∧ ¬T y ∧ ∀ i j,A i → A j → i≠j → adj G i y ∨ adj G j y := by
  obtain ⟨y,hy,ht',hh⟩ := ha 4 (by omega) (by omega) T (by omega)
  have hs := cardSubtract (show inside (into G A y) A from fun _ h => h.1)
  unfold rowNeed at hh
  refine ⟨y,hy,ht',?_⟩
  intro i j hi hj he
  by_cases h : adj G i y
  · exact .inl h
  right;apply Classical.byContradiction;intro hv
  have h₃ : diffV A (into G A y) i := ⟨hi,fun h' => h (adjSym h'.2)⟩
  have h₄ : without (diffV A (into G A y)) i j :=
    ⟨⟨hj,fun h' => hv (adjSym h'.2)⟩,he.symm⟩
  have := removeOneCard h₃;have :=removeOneCard h₄;omega

theorem threePairs (ha : Roomy G A B (card A+q) (2*q)) (hd : q+2≤card A)
    (h₁ : 4≤card A) (hi : A i) (hj : A j) (hz : A z) (hn : i≠j) (ni : i≠z) (nj : j≠z)
    (h₀ : card (shared G B i j)≤1) (h₃ : card (shared G B i z)≤1) :
    2≤card (shared G B j z) := by
  apply Nat.le_of_not_gt;intro hv
  obtain ⟨y,hy,hu,hs⟩ := ha.findTwo hd h₁
    (T:=unionV (unionV (shared G B i j) (shared G B i z)) (shared G B j z))
    (Nat.le_trans (cardUnionCap ..) (Nat.add_le_add
      (Nat.le_trans (cardUnionCap ..) (by omega : _≤2)) (show _≤1 by omega)))
  have := hs i j hi hj hn
  have := hs i z hi hz ni
  have := hs j z hj hz nj
  simp only [unionV,shared,into] at hu
  grind

theorem twoPairs (ha : Roomy G A B (card A+q) (2*q)) (hd : q+2≤card A)
    (h₁ : 4≤card A) (hi : A i) (hj : A j) (hx : A x) (hy : A y)
    (_hn : i≠j) (_he : x≠y) (xi : x≠i) (xj : x≠j) (yi : y≠i) (yj : y≠j)
    (h₀ : card (shared G B i j)≤1) : 2≤card (shared G B x y) := by
  apply Nat.le_of_not_gt;intro hv
  obtain ⟨u,hu,ht,hs⟩ := ha.findTwo hd h₁ (T:=unionV (shared G B i j) (shared G B x y))
    (Nat.le_trans (cardUnionCap ..) (by omega))
  have := hs x i hx hi xi
  have := hs y i hy hi yi
  have := hs x j hx hj xj
  have := hs y j hy hj yj
  simp only [unionV,shared,into] at ht
  grind

theorem Roomy.center (ha : Roomy G A B (card A+q) (2*q)) (hd : q+2≤card A)
    (h₁ : 4≤card A) :
    ∃ z,A z ∧ ∀ x y,A x → A y → x≠y → x≠z → y≠z → 2≤card (shared G B x y) := by
  have hs (i j) : card (shared G B i j)=card (shared G B j i) := by
    have he : shared G B i j=shared G B j i := by funext x;exact propext and_comm
    rw [he]
  by_cases hh : ∃ i j,A i ∧ A j ∧ i≠j ∧ card (shared G B i j)≤1
  · obtain ⟨i,j,hi,hj,he,hh⟩ := hh
    by_cases hx : ∃ x,A x ∧ x≠i ∧ x≠j ∧ card (shared G B i x)≤1
    · obtain ⟨z,hz,hzi,hzj,hl⟩ := hx
      have ht (x) (hx : A x) (hxi : x≠i) (hxj : x≠j) : 2≤card (shared G B j x) := by
        by_cases he' : x=z
        · subst x;exact threePairs ha hd h₁ hi hj hz he hzi.symm hzj.symm hh hl
        exact twoPairs ha hd h₁ hi hz hj hx hzi.symm hxj.symm he.symm hzj.symm hxi he' hl
      refine ⟨i,hi,?_⟩
      intro x y hx hy hxy hxi hyi
      by_cases hxj : x=j
      · subst x;exact ht _ hy hyi hxy.symm
      by_cases hyj : y=j
      · subst y;rw [hs];exact ht _ hx hxi hxy
      exact twoPairs ha hd h₁ hi hj hx hy he hxy hxi hxj hyi hyj hh
    refine ⟨j,hj,?_⟩
    intro x y ha' hy hxy hxj hyj
    apply Nat.le_of_not_gt;intro hv
    by_cases hxi : x=i
    · subst x;exact hx ⟨_,hy,hxy.symm,hyj,by rw [hs] at hv ⊢;omega⟩
    by_cases hyi : y=i
    · subst y;exact hx ⟨_,ha',hxi,hxj,by rw [hs i x];omega⟩
    have := twoPairs ha hd h₁ hi hj ha' hy he hxy hxi hxj hyi hyj hh
    omega
  obtain ⟨i,hi⟩ := cardPos (S:=A) (by omega)
  exact ⟨i,hi,fun x y hx hy hn _ _ => Nat.le_of_not_gt fun hv => hh ⟨x,y,hx,hy,hn,by omega⟩⟩




end
end MixedForest
