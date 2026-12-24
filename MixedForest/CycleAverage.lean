import MixedForest.ShortSchedule

/-! # Averaging three prescribed cuts over the marked positions -/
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

structure Revolves (A : VSet n) (f : Fin n → Fin n) : Prop where
  stays : ∀ i,A i → A (f i)
  faithful : ∀ i j,A i → A j → f i=f j → i=j

theorem Revolves.image (h : Revolves A f) : forward f A=A := by
  have e : forward f A=verts ((vertices A).map f) := by
    funext x;apply propext
    simp [forward,verts,vertexMem]
  have hh := mappedDistinct (f:=f) (distinctVertices A)
    (fun _ hx _ hy => h.faithful _ _ (vertexMem.mp hx) (vertexMem.mp hy))
  apply insideEq
  · rintro _ ⟨x,hx,rfl⟩;exact h.stays _ hx
  rw [e,cardList hh,List.length_map];exact Nat.le_refl _

theorem Revolves.transport (h : Revolves A f) (ha : apart A W)
    (G : Graph n) : Tallied A (fun X => contacts G (forward f X) W)
      (fun i => card (into G W (f i))) := by
  have hi (X) (hx : inside X A) : inside (forward f X) A := by
    rintro _ ⟨j,hj,rfl⟩;exact h.stays _ (hx _ hj)
  have ht := contactTally G ha
  refine ⟨?_,?_,?_⟩
  · intro X hx he
    apply ht.zero _ (hi X hx)
    rintro ⟨_,i,h',_⟩;exact he ⟨i,h'⟩
  · intro X hx i h'
    have hh : forward f (without X i)=without (forward f X) (f i) := by
      funext y;apply propext
      constructor
      · rintro ⟨k,⟨hk,hk'⟩,rfl⟩
        exact ⟨⟨_,hk,rfl⟩,fun e => hk' (h.faithful _ _ (hx _ hk) (hx _ h') e)⟩
      rintro ⟨⟨k,hk,rfl⟩,he⟩
      exact ⟨k,⟨hk,fun e => he (congrArg f e)⟩,rfl⟩
    rw [hh]
    exact ht.step _ (hi X hx) (f i) ⟨_,h',rfl⟩
  intro X Y hx hy
  have hh : forward f (diffV X Y)=diffV (forward f X) (forward f Y) := by
    funext y;apply propext
    constructor
    · rintro ⟨i,⟨hi,hn⟩,rfl⟩
      refine ⟨⟨i,hi,rfl⟩,?_⟩
      rintro ⟨j,hj,e⟩
      exact hn (h.faithful _ _ (hx _ (hy _ hj)) (hx _ hi) e ▸ hj)
    rintro ⟨⟨i,hi,rfl⟩,he⟩
    exact ⟨_,⟨hi,fun h' => he ⟨_,h',rfl⟩⟩,rfl⟩
  rw [hh];apply ht.split _ _ (hi X hx)
  rintro _ ⟨i,hi,rfl⟩;exact ⟨i,hy _ hi,rfl⟩

theorem rotationSum (ha : apart A W) (hf : Revolves A f) (hg : Revolves A g)
    (hp : ∀ i,A i → card (into G W i)+card (into G W (f i))+card (into G W (g i))≤cap) :
    3*contacts G A W ≤ cap*card A := by
  have ht := (((contactTally G ha).add (hf.transport ha G)).add (hg.transport ha G)).maxCost
    (fun _ h => h) hp
  rw [hf.image,hg.image] at ht
  omega


theorem twoReps (ha : 1≤card A) (hb : 1≤card B) (hh : 2<card A+card B) :
    ∃ x y,A x ∧ B y ∧ x≠y := by
  obtain ⟨x,hx⟩ := cardPos ha
  obtain ⟨y,hy⟩ := cardPos hb
  by_cases hm : 2≤card B
  · have := cardMinAfter B x
    obtain ⟨z,hz⟩ := cardPos (S:=without B x) (by omega)
    exact ⟨_,_,hx,hz.1,hz.2.symm⟩
  have := cardMinAfter A y
  obtain ⟨z,hz⟩ := cardPos (S:=without A y) (by omega)
  exact ⟨_,_,hz.1,hy,hz.2⟩

theorem threeReps (hs : 4≤card W) (ha : 1≤card A) (hb : 1≤card B)
    (hc : 1≤card U) (hi : inside A W) (hj : inside B W) (hk : inside U W)
    (hh : card W+2<card A+card B+card U) :
    ∃ x y z,A x ∧ B y ∧ U z ∧ x≠y ∧ x≠z ∧ y≠z := by
  have := cardMono hi;have := cardMono hj;have := cardMono hk
  by_cases h : 3≤card U
  · obtain ⟨x,y,hx,hy,hne⟩ := twoReps ha hb (by omega)
    obtain ⟨z,hz,hz₁,hz₂⟩ := moreThanTwoRows h x y
    exact ⟨_,_,_,hx,hy,hz,hne,hz₁.symm,hz₂.symm⟩
  by_cases h' : 3≤card B
  · obtain ⟨x,z,hx,hz,hne⟩ := twoReps ha hc (by omega)
    obtain ⟨y,hy,hy₁,hy₂⟩ := moreThanTwoRows h' x z
    exact ⟨_,_,_,hx,hy,hz,hy₁.symm,hne,hy₂⟩
  obtain ⟨y,z,hy,hz,hne⟩ := twoReps hb hc (by omega)
  obtain ⟨x,hx,hx₁,hx₂⟩ := moreThanTwoRows (S:=A) (by omega) y z
  exact ⟨_,_,_,hx,hy,hz,hx₁,hx₂,hne⟩

theorem rotatedStarts (ha : apart A W) (hf : Revolves A f) (hg : Revolves A g)
    (hs : 4≤card W) (hx : ∀ i,A i → ∃ x,W x ∧ adj G x i)
    (hp : 3*holes G A W<2*card A*(card W-1)) :
    ∃ i y z v, A i ∧ W y ∧ W z ∧ W v ∧
      adj G y i ∧ adj G z (f i) ∧ adj G v (g i) ∧ y≠z ∧ y≠v ∧ z≠v := by
  have h₀ : ∃ i,A i ∧ card W+2<card (into G W i)+card (into G W (f i))+
      card (into G W (g i)) := by
    apply Classical.byContradiction;intro h
    have hh := rotationSum (cap:=card W+2) (G:=G) ha hf hg
      (fun i hi => Nat.le_of_not_gt fun ht => h ⟨_,hi,ht⟩)
    have := holesTotal G ha
    have := congrArg (card A*·) (Nat.sub_add_cancel (show 1≤card W by omega))
    grind
  obtain ⟨i,hi,hh⟩ := h₀
  have hi' (j) (hj : A j) : 1≤card (into G W j) := by
    obtain ⟨x,hw,hj'⟩ := hx _ hj
    have := removeOneCard (show into G W j x from ⟨hw,adjSym hj'⟩);omega
  obtain ⟨y,z,v,hy,hz,hv,he⟩ := threeReps hs (hi' i hi) (hi' _ (hf.stays _ hi))
    (hi' _ (hg.stays _ hi)) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) hh
  exact ⟨i,_,_,_,hi,hy.1,hz.1,hv.1,adjSym hy.2,adjSym hz.2,adjSym hv.2,he⟩


def stride (f : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0,i => i
  | k+1,i => stride f k (f i)

theorem Orbit.turnAt {H₀ : WalkList n} (h : Orbit G S (H₀++i::P) f)
    (hk : k≤P.length) :
    (i::P)[k]?=some (stride f k i) := by
  induction k generalizing H₀ i P with
  | zero => rfl
  | succ k ih =>
    cases P with
    | nil => simp at hk
    | cons y P =>
      change (y::P)[k]?=some (stride f k (f i))
      rw [h.insideStep]
      exact ih (H₀:=H₀++[i]) (by simpa using h) (by simpa using hk)

theorem Orbit.evenTurn (h : Orbit G S C f)
    (ha : inside A (verts C)) (hs : ∀ i,A i → ¬A (f i))
    (he : C.length ≤ 2*card A) (hk : k%2=0) : Revolves A (stride f k) := by
  have h₀ := h.opposite ha hs he
  obtain ⟨t,rfl⟩ : ∃ t,k=2*t := ⟨k/2,by omega⟩
  clear hk
  induction t with
  | zero => exact ⟨fun _ h=>h,fun _ _ _ _ e =>e⟩
  | succ t hh =>
    rw [Nat.mul_succ]
    refine ⟨fun i hi => hh.stays _ (h₀ _ hi),?_⟩
    intro i j hi hj e
    exact h.inject (ha _ hi) (ha _ hj)
      (h.inject (h.step (ha _ hi)) (h.step (ha _ hj))
        (hh.faithful _ _ (h₀ _ hi) (h₀ _ hj) e))

end
end MixedForest
