import MixedForest.HeavyAnchor

/-! # An extremal pair graph for the two smallest Hall families -/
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


theorem smallPairCharge (ha : apart A B) (hi : A i) (hj : A j) (hn : i≠j)
    (hl : card (shared G B i j)≤1) :
    holes G (without (without A i) j) B+card B≤holes G A B+1 := by
  have := sharedSize G B i j
  have := holesStep G ha hi
  have := holesStep G (show apart (without A i) B from fun _ hi => ha _ hi.1)
    (show without A i j from ⟨hj,hn.symm⟩)
  omega

theorem thirdLarge (ha : apart A B) (hd : holes G A B+4≤2*card B)
    (hi : A i) (hj : A j) (hz : A z) (hn : i≠j) (ni : i≠z) (nj : j≠z)
    (h₀ : card (shared G B i j)≤1) (h₁ : card (shared G B i z)≤1) :
    2≤card (shared G B j z) := by
  have hc := jointThreePrice (G:=G) ha hi hj hz hn ni nj
  let U := into G B i
  let V := into G B j
  let W := into G B z
  have h : inside (unionV (unionV U V) W) B :=
    fun _ h => h.elim (fun h => h.elim And.left And.left) And.left
  have he : inside (fun t => unionV U V t ∧ W t) (unionV (shared G B i z) (shared G B j z)) :=
    fun _ h => h.1.elim (fun hu => .inl ⟨hu,h.2⟩) (fun hv => .inr ⟨hv,h.2⟩)
  have hl : card (unionV U V)+card (shared G B i j)=card U+card V := sizeIntersect U V
  have hh := sizeIntersect (unionV U V) W
  have := cardMono h
  have := cardMono he
  have := sizeIntersect (shared G B i z) (shared G B j z)
  change 3*card B≤holes G A B+card U+card V+card W at hc
  omega

theorem awayLarge (ha : apart A B) (hd : holes G A B+4≤2*card B)
    (hi : A i) (hj : A j) (hx : A x) (hy : A y)
    (hn : i≠j) (he : x≠y) (xi : x≠i) (xj : x≠j) (yi : y≠i) (yj : y≠j)
    (h₀ : card (shared G B i j)≤1) : 2≤card (shared G B x y) := by
  apply Nat.le_of_not_gt;intro hv
  have := smallPairCharge ha hi hj hn h₀
  have := smallPairCharge (show apart (without (without A i) j) B from fun _ h => ha _ h.1.1)
    ⟨⟨hx,xi⟩,xj⟩ ⟨⟨hy,yi⟩,yj⟩ he (by omega : card (shared G B x y)≤1)
  omega

theorem commonCenter (ha : apart A B) (hd : holes G A B+4≤2*card B)
    (hn : 0<card A) :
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
        · subst x;exact thirdLarge ha hd hi hj hz he hzi.symm hzj.symm hh hl
        exact awayLarge ha hd hi hz hj hx hzi.symm hxj.symm he.symm hzj.symm hxi he' hl
      refine ⟨i,hi,?_⟩
      intro x y hx hy hxy hxi hyi
      by_cases hxj : x=j
      · subst x;exact ht _ hy hyi hxy.symm
      by_cases hyj : y=j
      · subst y;rw [hs];exact ht _ hx hxi hxy
      exact awayLarge ha hd hi hj hx hy he hxy hxi hxj hyi hyj hh
    refine ⟨j,hj,?_⟩
    intro x y ha' hy hxy hxj hyj
    apply Nat.le_of_not_gt;intro hv
    by_cases hxi : x=i
    · subst x;exact hx ⟨_,hy,hxy.symm,hyj,by rw [hs] at hv ⊢;omega⟩
    by_cases hyi : y=i
    · subst y;exact hx ⟨_,ha',hxi,hxj,by rw [hs i x];omega⟩
    have := awayLarge ha hd hi hj ha' hy he hxy hxi hxj hyi hyj hh
    omega
  obtain ⟨i,hi⟩ := cardPos hn
  exact ⟨i,hi,fun x y hx hy hn _ _ => Nat.le_of_not_gt fun hv => hh ⟨x,y,hx,hy,hn,by omega⟩⟩


theorem twinSlotPrice (hk : 3≤k) (hr : k+3≤m) :
    2*m≤((k+1)/2)*(m+1-k)+6 := by
  by_cases h : k=3
  · subst k;omega
  have h' : k*(m+1-k)≥4*(m-3) := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
    rw [ht,show k+3+t+1-k=4+t by omega,show k+3+t-3=k+t by omega,hs]
    grind
  have := Nat.mul_le_mul_right (m+1-k) (show k≤2*((k+1)/2) by omega)
  rw [Nat.mul_assoc] at this
  omega

theorem twinSlotFill (ha : apart A B) (hf : distinctOn f I)
    (hl : card I+3≤card B) (hd : holes G A B+7≤2*card B)
    (hz : Fin n) (h₀ : ∀ i, I i → 1≤card (slot G A B f i))
    (h₁ : ∀ i, I i → i≠hz → 2≤card (slot G A B f i)) :
    ∃ g, Slotting G A B I f g := by
  have h (U) (hi : inside U I) : card U≤card (hallChoices (slot G A B f) U) := by
    apply Nat.le_of_not_gt;intro hh
    have hv (i) (hu : U i) : card (slot G A B f i)<card U :=
      Nat.lt_of_le_of_lt (cardMono (fun _ hx => ⟨i,hu,hx⟩)) hh
    by_cases hu : 3≤card U
    · have := slotLoss ha hf hi hh
      have := twinSlotPrice (k:=card U) (m:=card B) hu (by have := cardMono hi;omega)
      omega
    by_cases h' : 2≤card U
    · obtain ⟨a,b,ha',hb',hn⟩ := twoVerts h'
      by_cases h'' : a=hz
      · subst hz;have := h₁ b (hi b hb') hn.symm;have := hv b hb';omega
      have := h₁ a (hi a ha') h'';have := hv a ha';omega
    obtain ⟨a,ha⟩ := cardPos (show 0<card U by omega)
    have := h₀ a (hi a ha);have := hv a ha;omega
  obtain ⟨g,hg,hj⟩ := hallSubset hz _ I _ (Nat.le_refl _) h
  exact ⟨g,hj,hg⟩

theorem terminalSlots (ha : apart A B)
    (hf : distinctOn f I) (hl : card I+3≤card B) (hd : holes G A B+7≤2*card B)
    (hc : ∀ x y,A x → A y → x≠y → x≠z → y≠z → 2≤card (shared G B x y))
    (hu : B u) (hu' : ∀ x, A x → adj G x u)
    (hv : ∀ x, A x → 2≤card (into G B x))
    (hi : I i) (hi' : ¬A i) (hz : f i=z) :
    ∃ g, Slotting G A B I f g := by
  apply twinSlotFill ha hf hl hd z
  · intro j _
    have := removeOneCard (show slot G A B f j u from ⟨hu,hu' _,hu' _⟩)
    omega
  intro j hj hjz
  by_cases hx : A j
  · by_cases hy : A (f j)
    · have hn : f j≠z := fun he => hi' (hf _ _ hj hi (he.trans hz.symm) ▸ hx)
      by_cases he : j=f j
      · apply Nat.le_trans (hv j hx) (cardMono (T:=slot G A B f j) ?_)
        intro a ha
        exact ⟨ha.1,fun _ => ha.2,fun _ => by rw [←he];exact ha.2⟩
      exact Nat.le_trans (hc j (f j) hx hy he hjz hn)
        (cardMono (fun _ ha => ⟨ha.1.1,fun _ => ha.1.2,fun _ => ha.2.2⟩))
    exact Nat.le_trans (hv j hx) (cardMono (fun _ ha =>
      ⟨ha.1,fun _ => ha.2,fun h => (hy h).elim⟩))
  by_cases hy : A (f j)
  · exact Nat.le_trans (hv _ hy) (cardMono (fun _ ha =>
      ⟨ha.1,fun h => (hx h).elim,fun _ => ha.2⟩))
  exact Nat.le_trans (by omega : 2≤card B) (cardMono (fun _ ha =>
      ⟨ha,fun h => (hx h).elim,fun h => (hy h).elim⟩))

end
end MixedForest
