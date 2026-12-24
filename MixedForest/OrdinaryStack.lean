import MixedForest.DonorReturn

/-! # Contacts with a disjoint family of ordinary paths -/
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

def addTwoRows (A : VSet n) (x y : Fin n) : VSet n :=
  fun z => A z ∨ z=x ∨ z=y

structure TestedStack (G : Graph n) (W B : VSet n) (J : List Nat) : Prop where
  apart' : apart W B
  tiles : Tiles G B J
  test : ∀ x y, W x → W y → x≠y → ¬Packs G (addTwoRows B x y) (2::J)

theorem SingleFold.stack (h : SingleFold c G W A B a J) : TestedStack G W B J := by
  refine ⟨h.sizes.2.2,h.others,?_⟩
  intro x y hx hy _ hv
  exact h.blockedOrdinary (hv.mono (by intro z hz;unfold addTwoRows at hz;unfold unionV;grind))

theorem testedPeel (h : TestedStack G W B J) (ht : inside T B) (hh : J.Perm (k::F))
    (hk : Tiles G T [k]) (hB : Tiles G (diffV B T) F) :
    RowTests G W T k ∧ TestedStack G W (diffV B T) F := by
  have hw := h.apart'
  refine ⟨⟨fun i hi hj => hw i hi (ht _ hj),hk,?_⟩,
    fun i hi hj => hw i hi hj.1,hB,?_⟩
  · intro x y hx hy hn hp
    have hz := hp.append hB.1 (by
      intro i hi hj
      rcases hi with hi|rfl|rfl
      · exact hj.2 hi
      · exact hw _ hx hj.1
      exact hw _ hy hj.1)
    apply h.test x y hx hy hn
    apply (hz.perm ((List.Perm.swap _ _ F).trans (hh.symm.cons 2))).mono
    intro i hi
    rcases hi with (hi|hi)|hi
    · exact .inl (ht _ hi)
    · exact .inr hi
    exact .inl hi.1
  intro x y hx hy hn hp
  have hz := hk.1.append hp (by
    intro i hi hj
    rcases hj with hj|rfl|rfl
    · exact hj.2 hi
    · exact hw _ hx (ht _ hi)
    exact hw _ hy (ht _ hi))
  apply h.test x y hx hy hn
  apply (hz.perm ((List.Perm.swap _ _ F).trans (hh.symm.cons 2))).mono
  intro i hi
  rcases hi with hi|(hi|hi)
  · exact .inl (ht _ hi)
  · exact .inl hi.1
  exact .inr hi

theorem TestedStack.mean (h : TestedStack G W B J)
    (hj : ∀ i∈J, 2≤i) (hw : 3≤card W) :
    contacts G W B≤matchingBudget J*card W := by
  induction J generalizing B with
  | nil =>
    have hh := h.tiles.2
    have hn := contactsMax (k:=0) h.apart' (fun i _ =>
      Nat.le_trans (intoCap G B i) (by simpa using Nat.le_of_eq hh.symm))
    exact hn
  | cons k F ih =>
    have hk := hj k (by simp)
    obtain ⟨P,hp,hl,ht⟩ := h.tiles.rest (by omega)
    have hs := hp.2.2.1
    have ha : Tiles G (verts P) [k] := by rw [←hl];exact Tiles.ofPath hp
    obtain ⟨hu,hb⟩ := testedPeel h hs (.refl _) ha ht
    have hf := ih hb (fun i hi => hj _ (by simp [hi]))
    have he := hu.mean hk hw
    rw [contacts_comm,contacts_split G hs (fun i hi hj => h.apart' i hj hi),
      contacts_comm,contacts_comm G (diffV B (verts P)),matchingBudget,Nat.add_mul]
    omega

theorem TestedStack.subset (h : TestedStack G W B J) (hi : inside U W) :
    TestedStack G U B J :=
  ⟨fun _ hm => h.apart' _ (hi _ hm),h.tiles,fun _ _ hx hy => h.test _ _ (hi _ hx) (hi _ hy)⟩

/-- The exposed path and its donors are part of the assertion. -/
def Removable (G : Graph n) (W B : VSet n) (J : List Nat) :=
  ∃ t T F P U x y, 1≤t ∧ J.Perm ((2*t+1)::F) ∧ inside T B ∧
    Tiles G (diffV B T) F ∧ W x ∧ W y ∧ ExchangeSites G T P U x y t

theorem TestedStack.light (h : TestedStack G W B J)
    (hj : ∀ i∈J, 2≤i) (hn : ¬Removable G W B J) :
    ∃ L, inside L W ∧ card W ≤ card L + J.length ∧
    ∀ i, L i → card (into G B i)+oddCount J ≤ matchingBudget J := by
  induction J generalizing B W with
  | nil =>
    have hh := h.tiles.2
    exact ⟨W,fun _ h => h,by simp,fun i _ =>
      Nat.le_trans (intoCap G B i) (by simpa [matchingBudget] using Nat.le_of_eq hh.symm)⟩
  | cons k J ih =>
    have hk := hj k (by simp)
    obtain ⟨P,hp,hl,ht⟩ := h.tiles.rest (by omega)
    have hs := hp.2.2.1
    have ha : Tiles G (verts P) [k] := by rw [←hl];exact Tiles.ofPath hp
    obtain ⟨hu,hb⟩ := testedPeel h hs (.refl _) ha ht
    have hu' : ∃ L, inside L W ∧ card W ≤ card L + 1 ∧
        ∀ i, L i → card (into G (verts P) i)+(if k%2=1 then 1 else 0) ≤ k/2 := by
      split
      next ho =>
        have he : k=2*(k/2)+1 := by omega
        have hl := manyLowRows (G:=G) (W:=W) (A:=verts P) (t:=k/2-1) (by
          intro x y hx hy hne
          apply Classical.byContradiction;intro hno
          have hb₁ : RowTests G W (verts P) (2*(k/2)+1) := by rw [←he];exact hu
          obtain ⟨Q,U,hx'⟩ := hb₁.exchanges (by omega) hx hy hne (by omega) (by omega)
          exact hn ⟨_,_,_,_,_,_,_,by omega,by rw [←he],hs,ht,hx,hy,hx'⟩)
        obtain ⟨L,hi,he,hh⟩ := hl
        exact ⟨L,hi,he,fun i h => by have := hh _ h;omega⟩
      simpa using hu.light hk
    obtain ⟨L,hi,he,hh⟩ := hu'
    obtain ⟨V,hv,he',hv'⟩ := ih (hb.subset hi) (fun i hi => hj _ (by simp [hi])) (by
      rintro ⟨t,T,F,Q,U,x,y,ht',hπ,hT,hF,hx,hy,ht''⟩
      apply hn
      have hD : diffV (diffV B (verts P)) T = diffV (diffV B T) (verts P) := by
        funext i;apply propext;unfold diffV;grind
      have hs' : inside (verts P) (diffV B T) := fun i h => ⟨hs _ h,fun hh => (hT _ hh).2 h⟩
      have hx' : Tiles G (diffV B T) (k::F) := by
        have hg := ha.1.append hF.1 (fun i hi h => h.1.2 hi)
        refine ⟨hg.mono (by intro i h;exact h.elim (hs' _) (fun h => ⟨h.1.1,h.2⟩)),?_⟩
        have hh := hF.2
        rw [hD] at hh
        have ha' := ha.2
        have := cardSubtract hs'
        simp at ha' ⊢;omega
      exact ⟨t,T,k::F,Q,U,x,y,ht',(hπ.cons k).trans (.swap ..),
        fun _ h => (hT _ h).1,hx',hi _ hx,hi _ hy,ht''⟩)
    refine ⟨V,fun _ h => hi _ (hv _ h),by simp;omega,?_⟩
    intro i hii
    have hm := hh i (hv _ hii)
    have := hv' i hii
    rw [intoSplit G i hs,matchingBudget,oddCount]
    split at hm <;> omega

end
end MixedForest
