import MixedForest.FirstTriple

/-! # Coalescing the low palette leaves a matching -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d D N : Nat} {L₀ : List Nat}

/-- All edges except those in a single color class form a matching on the low set. -/
structure LowMatching (c : Coloring n) (G : Graph n) (A : VSet n) (L₀ : List Nat) : Prop where
  single : oneCommon (colors c (endsIn A)) L₀
  spare : ∀ x y z, A x → A y → A z → x ≠ z → adj G y x → adj G y z →
    col c y x ∈ L₀ ∨ col c y z ∈ L₀

theorem Trial.matching (h : Trial c J N D) (hr : rep c G)
    (hl : Level c G d) (hu : J.sum ≤ card (upperRows G d))
    (hm : ∀ u, J.sum ≤ u → u ≤ n-1 → antiRamsey u J + n ≤ UsesColors c) :
    ∃ L₀, LowMatching c G (lowerRows G d) L₀ := by
  let A := lowerRows G d
  by_cases hz : 0 < card A
  · have hA := cardOutside A
    have h2 := hl.no.bound
    have h3 := hl.spokes.price hr.1
    rw [repSize hr] at h3
    change palette c A ≤ card A-1 at h2
    change UsesColors c ≤ countIn (externalFresh c G A) (outside A) + palette c A + card (outside A) at h3
    have h4 := hm _ hu (show card (outside A)≤ n-1 by omega)
    change antiRamsey (card (outside A)) J + n ≤ _ at h4
    obtain ⟨ps,hp,hi,hc,he⟩ :=
      coalescedCopy (S:=outside A) (J:=J) (L₀:=colors c (endsIn A))
        (rainbowSub (G:=G) (H:=externalFresh c G A) hr.1 (fun _ h => h.1))
        (fun _ _ h _ _ _ hh => (h.2 hh).elim) (by omega)
    refine ⟨_,he,?_⟩
    intro x y z hx hy hz hne ha hb
    apply Classical.or_iff_not_imp_left.mpr;intro hm
    apply Classical.byContradiction;intro hn
    apply h.avoid
    have hv : col c x y ≠ col c y z := fun hu => hne (spokeUnique hr.1 ha hb ((colSym _ _ _).symm.trans hu))
    exact tripleOff hp hc (fun h => hi _ h hx) (fun h => hi _ h hy) (fun h => hi _ h hz)
      (by have := adjNe ha;have := adjNe hb;simp;grind) hv
      (by rw [colSym];exact hm) hn
  exact ⟨[],fun _ _ _ _ h => by simp at h,fun x _ _ hx => (hz (by have := removeOneCard (X:=A) hx;omega)).elim⟩

theorem evenParentMono (hs : ∀ i∈J, 2≤i) (ho : oddCount J=0) (h2 : 2 ∉ J)
    (hm : 3≤matchingBudget J) (hu : J.sum≤m) (hn : m≤n) :
    antiRamsey m J ≤ antiRamsey n J := by
  have h₁ := evenParent hs ho h2 hm hu
  have h₂ := evenParent hs ho h2 hm (Nat.le_trans hu hn)
  have ha := sum_eq_twice_budget_add_oddCount J
  have hb := splitExact (b:=matchingBudget J-2) (n:=m) (by omega)
  have hc := splitExact (b:=matchingBudget J-2) (n:=n) (by omega)
  have hd := Nat.mul_le_mul_left (matchingBudget J-2) hn
  unfold directPrice at *
  omega


/-- All but one of the borderline vertices have a distinct private extension
if their degree in the high set falls short. -/
structure NearRegular (G : Graph n) (d : Nat) (S T B : VSet n) : Prop where
  small : card B ≤ 1
  marked : inside B T
  regular : ∀ u, S u → ¬T u → d ≤ degreeIn G S u
  total : ∀ u, S u → d ≤ deg G u
  mild : ∀ u, S u → ¬B u → d ≤ degreeIn G S u + 1
  floor : ∀ u, S u → d ≤ degreeIn G S u + 2
  separate : ∀ u v x, S u → T u → ¬B u → S v → T v → ¬B v → ¬S x →
    adj G u x → adj G v x → u=v

theorem LowMatching.loss (h : LowMatching c G A L₀)
    (hr : rainbow c G) (hx : A x) (hi : inside S A) :
    card (into G S x) ≤ 2 ∧
    (¬ (∃ v, S v ∧ adj G x v ∧ col c x v ∈ L₀) → card (into G S x) ≤ 1) := by
  let B := fun v => into G S x v ∧ col c x v ∈ L₀
  have hb : card B ≤ 1 := by
    apply Nat.le_of_not_gt;intro ht
    obtain ⟨u,v,⟨⟨hu,ha⟩,hc⟩,⟨⟨hv,hb⟩,hd⟩,hne⟩ := twoVerts (A:=B) ht
    exact hne (spokeUnique hr ha hb (h.single _ _ (lowColor c hx (hi _ hu) (adjNe ha))
      (lowColor c hx (hi _ hv) (adjNe hb)) hc hd))
  have hy : card (diffV (into G S x) B) ≤ 1 := by
    apply Nat.le_of_not_gt;intro ht
    obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=diffV (into G S x) B) ht
    rcases h.spare u x v (hi _ hu.1.1) hx (hi _ hv.1.1) hne hu.1.2 hv.1.2 with he|he
    · exact hu.2 ⟨hu.1,he⟩
    exact hv.2 ⟨hv.1,he⟩
  have hh := cardSubtract (show inside B (into G S x) from fun _ h => h.1)
  refine ⟨by omega,fun he => ?_⟩
  have h0 : ¬0<card B := fun hh => by
    obtain ⟨v,hv⟩ := cardPos hh
    exact he ⟨v,hv.1.1,hv.1.2,hv.2⟩
  omega

theorem LowMatching.near (hm : LowMatching c G (lowerRows G d) L₀)
    (hg : Balanced c G) (hl : Level c G d) (hd : 1≤d)
    :
    ∃ B, NearRegular G d (upperRows G (d-1)) (levelSet G d) B := by
  let S := upperRows G (d-1)
  let T := levelSet G d
  let L := lowerRows G (d-1)
  let B := fun v => T v ∧ ∃ a, L a ∧ adj G v a ∧ col c v a ∈ L₀
  have hi : inside L (lowerRows G d) := fun _ h => Nat.le_trans h (Nat.sub_le _ _)
  have ht : inside T (lowerRows G d) := fun _ h => Nat.le_of_eq h
  have hu' : inside T S := by unfold inside S T levelSet upperRows outside lowerRows;intro x;omega
  have hR (v) (hv : S v) (ht' : ¬T v) : d ≤ degreeIn G S v := by
    have ha := hg.atMostOne (a:=v) hl.spokes hi (by
      intro u hu;unfold L lowerRows at hu
      unfold T levelSet at ht';unfold S upperRows outside lowerRows at hv;omega)
    have he := upperDegreeSplit G (S:=L) hv
    change deg G v = degreeIn G S v+_ at he
    unfold T levelSet at ht'
    unfold S upperRows outside lowerRows at hv
    omega
  refine ⟨B,?_,fun _ h => h.1,hR,?_,?_,?_,?_⟩
  · apply Nat.le_of_not_gt;intro h
    obtain ⟨a,b,⟨ha,u,hu,hu',hc⟩,⟨hb,v,hv,hv',hd'⟩,hne⟩ := twoVerts (A:=B) h
    have he := hm.single _ _ (lowColor c (ht _ ha) (hi _ hu) (adjNe hu'))
      (lowColor c (ht _ hb) (hi _ hv) (adjNe hv')) hc hd'
    have hbl : ¬L b := by unfold T levelSet at hb;unfold L lowerRows;omega
    obtain ⟨e,he',heG⟩ := hu'
    obtain ⟨f,hf,hfG⟩ := hv'
    rw [←eqCol c he',←eqCol c hf] at he
    have hef := repInject hg.full.1 heG hfG he
    subst f
    exact ((pairEnds he').2.2 b (pairEnds hf).1).elim (Ne.symm hne) (fun h => hbl (h.symm ▸ hu))
  · intro u hu;unfold upperRows outside lowerRows at hu;omega
  · intro u hu hb
    by_cases hv : T u
    · have hx := (hm.loss hg.full.1 (ht _ hv) hi).2 (fun h => hb ⟨hv,h⟩)
      have := upperDegreeSplit G (S:=L) hu
      change d ≤ degreeIn G (outside L) u + 1
      change deg G u=d at hv;omega
    exact Nat.le_succ_of_le (hR _ hu hv)
  · intro u hu
    by_cases hv : T u
    · have hx := (hm.loss hg.full.1 (ht _ hv) hi).1
      have := upperDegreeSplit G (S:=L) hu
      change d ≤ degreeIn G (outside L) u + 2
      change deg G u=d at hv;omega
    have := hR _ hu hv;unfold S at this;omega
  · intro u v x _ hu hu' _ hv hv' hx ha hb
    have hx' : L x := Classical.byContradiction hx
    apply Classical.byContradiction;intro hne
    rcases hm.spare u x v (ht _ hu) (hi _ hx') (ht _ hv) hne (adjSym ha) (adjSym hb) with h|h
    · exact hu' ⟨hu,x,hx',ha,by rwa [colSym]⟩
    exact hv' ⟨hv,x,hx',hb,by rwa [colSym]⟩


theorem lowerLevelSize (G : Graph n) (hd : 1≤d) :
    card (upperRows G d) + card (levelSet G d) = card (upperRows G (d-1)) := by
  symm
  apply partCardSplit (S:=upperRows G d) (V:=levelSet G d)
  · intro x hx hy
    unfold levelSet at hy;unfold upperRows outside lowerRows at hx;omega
  intro x;unfold upperRows outside lowerRows levelSet;omega

end
end MixedForest
