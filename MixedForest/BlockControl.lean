import MixedForest.GapBalance

/-! # Uniform prices with at most two costly unused vertices -/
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


def lowIn (G : Graph n) (b : Nat) (A : VSet n) : VSet n :=
  fun i => A i ∧ deg G i≤b

def paysSites (G : Graph n) (b : Nat) (W : VSet n) (P : WalkList n) : Prop :=
  ∀ y, W y → deg G y≤b → payMiddle (neighbors G y)
    (fun v => ¬lowIn G b (verts P) v) P

theorem nodupHits (Z : VSet n) (hp : P.Nodup) : hits Z P≤card Z := by
  apply lenSubset (hp.sublist (List.filter_sublist (p:=fun x => decide (Z x))))
    (r:=vertices Z)
  intro x hx
  exact vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem hitEq (G : Graph n) (x : Fin n) (hp : P.Nodup) :
    card (into G (verts P) x)=hits (neighbors G x) P := by
  refine Nat.le_antisymm (hitsInto (fun _ h => h)) ?_
  apply lenSubset (hp.sublist (List.filter_sublist (p:=fun i => decide (neighbors G x i))))
    (r:=vertices (into G (verts P) x))
  intro i hi
  obtain ⟨h,h'⟩ := List.mem_filter.mp hi
  exact vertexMem.mpr ⟨h,of_decide_eq_true h'⟩

/-- The excess at the distinguished row is paid for by one
coefficient for the number of light positions and a fixed number of
ordinary rows. -/
theorem blockSaving (hk : 2≤k) (hD : D=k/2-k%2)
    (hq : q≤2) (he : 2*q+2≤r) (ht : t≤D)
    (h : (a≤k/2 ∧ 3*t≤2*D+k%2+ℓ) ∨
      (a+2*t≤3*(k/2) ∧ 2*t≤D+ℓ)) :
    a+r*t+q*D ≤ (r+1)*D + 3*(k%2)+q*ℓ := by
  have hz := Nat.mul_le_mul_left r ht
  have hu := Nat.mul_le_mul_right (D-t) he
  rw [Nat.mul_sub,Nat.mul_sub, Nat.add_mul, Nat.add_mul] at hu
  rw [Nat.add_mul,Nat.one_mul]
  have : q=0 ∨ q=1 ∨ q=2 := by omega
  rcases this with hq|hq|hq <;> subst q <;> simp at hu ⊢ <;> omega

theorem rowSaving (h : RowTests G W (verts P) k) (hp : pathOn G (verts P) P)
    (hl : P.length=k) (hk : 2≤k) (hy : W y) (hx : W x) (hne : x≠y)
    (hD : D=k/2-k%2) (hL : paysSites G b W P) (hY : deg G y≤b)
    (ht : card (into G (verts P) y)≤D)
    (hi : omitSize (neighbors G y) P 0 →
      D<card (into G (verts P) x) ∨ omitSize (neighbors G x) P 0)
    (hq : q≤2) (he : 2*q+2≤r) :
    card (into G (verts P) x)+r*card (into G (verts P) y)+q*D ≤
      (r+1)*D + 3*(k%2)+q*card (lowIn G b (verts P)) := by
  have ho : x ∉ P := fun hi => h.apart' _ hx hi
  have ho' : y ∉ P := fun hi => h.apart' _ hy hi
  have hs := pathWiden hp (T:=fun v => verts P v ∨ v=x ∨ v=y) (fun _ h => .inl h)
  have hf := h.deny x y hx hy hne
  have hu := hL y hy hY
  have hb := nodupHits (lowIn G b (verts P)) hp.2.1
  have h₁ := hitEq G x hp.2.1
  have h₂ := hitEq G y hp.2.1
  have ho₁ (hc : D<card (into G (verts P) x)) : ¬omitSize (neighbors G y) P 0 := by
    intro h'
    by_cases hp₀ : k%2=1
    · exact oddEntryLoss hs (.inr (.inl rfl)) (.inr (.inr rfl)) ho ho' hne
        (t:=k/2) (by omega) (by omega) (by rwa [←show k=2*(k/2)+1 by omega])
        (by omega) (bracketEntry hs (.inr (.inr rfl)) ho' h')
    exact noLightEntry hs (.inr (.inl rfl)) (.inr (.inr rfl)) ho ho' hne hl hf (by omega) h'
  have hs' (h₀ : omitSize (neighbors G x) P 0) :=
    anchorCut hs (.inr (.inl rfl)) (.inr (.inr rfl)) ho ho' hne hl hf h₀
  apply blockSaving hk hD hq he ht
  by_cases hx₀ : k/2<card (into G (verts P) x)
  · obtain ⟨e,hu'⟩ := hs' (highInsertion (by omega))
    have := (sharedBalance hu hu').2 (ho₁ (by omega))
    exact .inr ⟨h.shift hk hx hy hne hx₀,by omega⟩
  left;refine ⟨by omega,?_⟩
  by_cases hh : omitSize (neighbors G y) P 0
  · obtain ⟨e,hu'⟩ := hs' ((hi hh).resolve_left (fun hh' => ho₁ hh' hh))
    have := (sharedBalance hu hu').1
    omega
  have := (gapBalance hu hh).1
  omega


/-- A pointwise charge can use all eligible rows at once. -/
theorem rowBill (hd : apart W B) (hx : W x) (hr : 2≤r) (hu : r≤card U)
    (hi : inside U (without W x))
    (h₁ : ∀ y, without W x y → card (into G B y)≤D)
    (h₂ : ∀ y,U y → card (into G B x)+r*card (into G B y)+a≤(r+1)*D+t) :
    contacts G W B+a≤D*card W+t := by
  obtain ⟨v,_,hv,_,_⟩ := twoVerts (Nat.le_trans hr hu)
  obtain ⟨k,⟨y,hy,hk⟩,hm⟩ := attain (fun m => ∃ y, U y ∧ card (into G B y)=m) n
    ⟨_,v,hv,rfl⟩ (by rintro _ ⟨i,_,rfl⟩;apply cardLe)
  have hh := h₂ _ hy
  rw [hk,Nat.add_mul,Nat.one_mul] at hh
  have hv := contactsMax (G:=G) (k:=k) (show apart U B from fun i hj => hd _ (hi i hj).1)
    (fun z hz => hm _ ⟨_,hz,rfl⟩)
  have hw : apart (without W x) B := fun i hj => hd _ hj.1
  have he := contactsMax (G:=G) (k:=D)
    (show apart (diffV (without W x) U) B from fun i hj => hw _ hj.1)
    (fun z hz => h₁ z hz.1)
  have hc := removeOneCard hx
  have hc' := cardSubtract hi
  have hb := h₁ y (hi _ hy)
  rw [hk] at hb
  have hcost := Nat.mul_le_mul_right (D-k) hu
  rw [Nat.mul_sub,Nat.mul_sub] at hcost
  have := Nat.mul_le_mul_left (card U) hb
  have := Nat.mul_le_mul_left r hb
  rw [contacts_step G hd hx,contacts_split G hi hw,
    show card W=card U+card (diffV (without W x) U)+1 by omega,
    Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_comm D (card U)]
  rw [Nat.mul_comm k (card U)] at hv
  omega


theorem pickException (hw : 2≤card W) (G : Graph n) (P : WalkList n)
    (he : ∀ i j,W i → W j → i≠j →
      card (into G (verts P) i)≤D ∨ card (into G (verts P) j)≤D) :
    ∃ x, W x ∧ (∀ y, without W x y → card (into G (verts P) y)≤D) ∧
      ∀ y, W y → omitSize (neighbors G y) P 0 →
      D<card (into G (verts P) x) ∨ omitSize (neighbors G x) P 0 := by
  by_cases hx : ∃ x, W x ∧ D<card (into G (verts P) x)
  · obtain ⟨x,hx,hd⟩ := hx
    exact ⟨_,hx,fun y hy => (he x y hx hy.1 hy.2.symm).resolve_left
      (Nat.not_le_of_lt hd),fun _ _ _ => .inl hd⟩
  have hh (x) (y) (hy : without W x y) : card (into G (verts P) y)≤D :=
    Nat.le_of_not_gt (fun h => hx ⟨_,hy.1,h⟩)
  by_cases h : ∃ y, W y ∧ omitSize (neighbors G y) P 0
  · obtain ⟨y,hy,he⟩ := h
    exact ⟨_,hy,hh y,fun _ _ _ => .inr he⟩
  obtain ⟨i,_,hi,_,_⟩ := twoVerts hw
  exact ⟨_,hi,hh i,fun y hy hf => False.elim (h ⟨_,hy,hf⟩)⟩

theorem blockBill (h : RowTests G W (verts P) k) (hp : pathOn G (verts P) P)
    (hl : P.length=k) (hk : 2≤k) (hD : D=k/2-k%2)
    (ha : card W ≤ card (lowIn G b W)+2)
    (hL : paysSites G b W P)
    (he : ∀ i j,W i → W j → i≠j →
      card (into G (verts P) i)≤D ∨ card (into G (verts P) j)≤D)
    (hq : q≤2) (hw : 2*q+5≤card W) :
    contacts G W (verts P)+q*D ≤ D*card W + 3*(k%2)+q*card (lowIn G b (verts P)) := by
  obtain ⟨x,hx,ht,hi⟩ := pickException (by omega) G P he
  let U := without (lowIn G b W) x
  have hu : inside U (without W x) := fun _ h => ⟨h.1.1,h.2⟩
  have hm : 2*q+2≤card U := by
    by_cases hh : lowIn G b W x
    · have := removeOneCard hh;unfold U;omega
    have he : U=lowIn G b W := by
      funext i;apply propext;unfold U without;grind
    rw [he];omega
  rw [Nat.add_assoc (D*card W)]
  apply rowBill h.apart' hx (by omega) hm hu ht
  intro y hy
  have he' := rowSaving h hp hl hk hy.1.1 hx hy.2.symm hD hL hy.1.2 (ht _ (hu _ hy))
    (hi _ hy.1.1) hq (Nat.le_refl (2*q+2))
  simpa only [Nat.add_assoc] using he'


theorem foldedBill (h : SingleFold c G W A B a J)
    (hp : pathOn G A P) (hl : P.length=2*a+2) (he : verts P=A)
    (ha : card W ≤ card (lowIn G b W)+2) (ht : 2≤a)
    (hL : paysSites G b W P)
    (hq : q≤2) (hw : 2*q+5≤card W) (hs : t≤1) :
    contacts G W A+ (q*(a-1)+t) ≤ (a-1)*card W+(q+t)*card (lowIn G b A) := by
  obtain ⟨x,_,hx,_,_⟩ := twoVerts (A:=W) (by omega)
  let U := without (lowIn G b W) x
  have hu : inside U (without W x) := fun _ h => ⟨h.1.1,h.2⟩
  have hm : 2*q+2≤card U := by
    by_cases hh : lowIn G b W x
    · have := removeOneCard hh;unfold U;omega
    have he : U=lowIn G b W := by
      funext i;apply propext;unfold U without;grind
    rw [he];omega
  apply rowBill h.sizes.2.1 hx (by omega) hm hu
    (fun y hy => by have := h.guard hy.1;omega)
  intro y hy
  have h₁ := h.guard hx
  have h₂ := h.guard hy.1.1
  have ho := h.sizes.2.1 y hy.1.1
  have hb : ¬Packs G (plusRoot A y) [2*a+1,2] := by
    intro hh
    have hv := hh.append h.others.1 (by
      intro i hi hj;rcases hi with rfl|hi
      · exact h.sizes.2.2 _ hy.1.1 hj
      exact h.split _ hi hj)
    exact h.no (((hv.perm (List.Perm.swap ..))).rainbowCopy h.full)
  obtain ⟨hi,hj⟩ := foldedGaps (pathWiden hp (T:=plusRoot A y) (fun _ h => .inr h))
    (.inl rfl) (by change ¬verts P y;rwa [he]) hl hb
  have hz := (gapBalance (hL y hy.1.1 hy.1.2) hi).2 hj
  have hd := nodupHits (lowIn G b A) hp.2.1
  have hh := hitEq G y hp.2.1
  rw [he] at hh hz
  have : q=0 ∨ q=1 ∨ q=2 := by omega
  have et : t=0 ∨ t=1 := by omega
  rcases this with e|e|e <;> subst q <;> rcases et with et|et <;> subst t <;> omega

end
end MixedForest
