import MixedForest.ArmPrices

/-! # Joining scripts for real seeds and alternating blocks -/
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

def anchorsUsed (A I : VSet n) (g : Fin n → Fin n) : VSet n :=
  fun x => (A x ∧ I x) ∨ ∃ i,I i ∧ g i=x

def solo (A I : VSet n) (f : Fin n → Fin n) : VSet n :=
  fun x => ∃ i,I i ∧ ((x=i ∧ A i ∧ ¬A (f i)) ∨ (x=f i ∧ ¬A i ∧ A (f i)))

def central (A U I : VSet n) (f : Fin n → Fin n) : VSet n :=
  fun i => I i ∧ A i ∧ A (f i) ∧ (U i ∨ U (f i))

/-- A script has I as its set of demands, Z as the domain reserved for
indices and K as its already used real seed. Only W is consumed by the
provisional matching, which is released before the last application of Hall. -/
structure Layout (G : Graph n) (A S U W Z K : VSet n) (F : List Nat)
    (m k : Nat) (I : VSet n) (f : Fin n → Fin n) : Prop where
  start : inside I Z
  stop : ∀ i, I i → Z (f i)
  inj : distinctOn f I
  proper : ∀ i,I i → i≠f i ∧ (A i ∨ A (f i))
  count : card I=m
  singles : k≤card (solo A I f)
  pins : ∃ g, Slotting G A W (central A U I f) f g
  pack : ∀ g,Slotting G A S I f g → Packs G (unionV K (anchorsUsed A I g)) F

def Planned (G : Graph n) (A S U W Z K : VSet n) (F : List Nat) (m k : Nat) : Prop :=
  ∃ I f, Layout G A S U W Z K F m k I f

theorem movePins (hp : Slotting G A W (central A U I f) f g)
    (ho : inside W V) : Slotting G A V (central A U I f) f g := by
  exact ⟨hp.1,fun i hi => ⟨ho _ (hp.2 i hi).1,(hp.2 i hi).2⟩⟩

theorem Planned.enlarge (h : Planned G A S U W Z K F m k)
    (hw : inside W V) (hz : inside Z X) (hk : inside K Y) :
    Planned G A S U V X Y F m k := by
  obtain ⟨I,f,ha⟩ := h
  obtain ⟨g,hg⟩ := ha.pins
  exact ⟨I,f,fun i hi => hz _ (ha.start i hi),fun i hi => hz _ (ha.stop i hi),
    ha.inj,ha.proper,ha.count,ha.singles,⟨g,movePins hg hw⟩,
    fun g hs => (ha.pack g hs).mono (fun _ h => h.elim (fun he => .inl (hk _ he)) Or.inr)⟩

theorem Layout.soloIn (h : Layout G A S U W Z K F m k I f) : inside (solo A I f) Z := by
  rintro _ ⟨i,h₁,⟨rfl,_,_⟩|⟨rfl,_,_⟩⟩
  · exact h.start _ h₁
  exact h.stop _ h₁

theorem slotAt {p₀ : Fin n → Fin n} (hg : Slotting G A S I f g) (hi : inside L I)
    (he : ∀ i,L i → f i = (p₀ : Fin n → Fin n) i) : Slotting G A S L p₀ g := by
  refine ⟨fun i j h h' => hg.1 _ _ (hi i h) (hi j h'),fun i h => ?_⟩
  have hx := hg.2 i (hi i h)
  unfold slot at *
  rwa [←he i h]

theorem anchorsUsedApart (ha : apart A S) (hg : Slotting G A S (unionV I L) f g)
    (hi : apart I L) : apart (anchorsUsed A I g) (anchorsUsed A L g) := by
  rintro x (⟨hx,hx'⟩|⟨i,hi',rfl⟩) (⟨hy,hy'⟩|⟨j,hj,he⟩)
  · exact hi _ hx' hy'
  · exact ha _ hx (he ▸ (hg.2 j (.inr hj)).1)
  · exact ha _ hy (hg.2 i (.inl hi')).1
  · exact hi _ hi' ((hg.1 j i (.inr hj) (.inl hi') he) ▸ hj)

theorem anchorsUsedIn (hg : Slotting G A S I f g) : inside (anchorsUsed A I g) (unionV A S) := by
  rintro _ (⟨hi,_⟩|⟨i,hi,rfl⟩)
  · exact .inl hi
  exact .inr (hg.2 i hi).1


theorem combineMaps (hf : distinctOn f I) (hg : distinctOn g L)
    (ha : apart I L) (hd : ∀ i j,I i → L j → f i≠g j) :
    ∃ φ,distinctOn φ (unionV I L) ∧ (∀ i,I i → φ i=f i) ∧ (∀ i,L i → φ i=g i) := by
  let φ i := if I i then f i else g i
  have h₁ (i) (hi : I i) : φ i=f i := by simp [φ,hi]
  have h₂ (i) (hi : L i) : φ i=g i := by simp [φ,show ¬I i from fun h => ha i h hi]
  refine ⟨φ,?_,h₁,h₂⟩
  rintro i j (hi|hi) (hj|hj) he
  · rw [h₁ _ hi,h₁ _ hj] at he
    exact hf _ _ hi hj he
  · rw [h₁ _ hi,h₂ _ hj] at he
    exact False.elim (hd _ _ hi hj he)
  · rw [h₂ _ hi,h₁ _ hj] at he
    exact False.elim (hd _ _ hj hi he.symm)
  rw [h₂ _ hi,h₂ _ hj] at he
  exact hg _ _ hi hj he

theorem Planned.append (ha : apart A S) (h : Planned G A S U W Z K F m k)
    (h' : Planned G A S U V X O J p t)
    (hw : apart W V) (hz : apart Z X) (hk : apart K O)
    (hc : apart (unionV K O) (unionV A S)) :
    Planned G A S U (unionV W V) (unionV Z X) (unionV K O) (F++J) (m+p) (k+t) := by
  obtain ⟨I,f,hf⟩ := h
  obtain ⟨L,g,hg⟩ := h'
  have hh : apart I L := fun i hi hl => hz _ (hf.start _ hi) (hg.start _ hl)
  obtain ⟨φ,hφ,h₁,h₂⟩ := combineMaps hf.inj hg.inj hh
    (fun i j hi hj he => hz _ (hf.stop _ hi) (he.symm ▸ hg.stop _ hj))
  refine ⟨unionV I L,φ,?_,?_,hφ,?_,?_,?_,?_,?_⟩
  · exact fun i hi => hi.elim (fun h => .inl (hf.start i h)) (fun h => .inr (hg.start i h))
  · rintro i (hi|hi)
    · rw [h₁ _ hi];exact .inl (hf.stop _ hi)
    rw [h₂ _ hi];exact .inr (hg.stop _ hi)
  · rintro i (hi|hi)
    · rw [h₁ _ hi];exact hf.proper _ hi
    rw [h₂ _ hi];exact hg.proper _ hi
  · rw [sizeDisjoint hh,hf.count,hg.count]
  · apply Nat.le_trans (Nat.add_le_add hf.singles hg.singles)
    rw [←sizeDisjoint (show apart (solo A I f) (solo A L g)
      from fun _ hi hj => hz _ (hf.soloIn _ hi) (hg.soloIn _ hj))]
    apply cardMono
    rintro x (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨i,.inl hi,by rw [h₁ _ hi];exact h⟩
    exact ⟨i,.inr hi,by rw [h₂ _ hi];exact h⟩
  · obtain ⟨g₁,hg₁⟩ := hf.pins
    obtain ⟨g₂,hg₂⟩ := hg.pins
    obtain ⟨χ,hχ,r₁,r₂⟩ := combineMaps hg₁.1 hg₂.1 (fun _ hi hj => hh _ hi.1 hj.1)
      (fun i j hi hj he => hw _ (hg₁.2 i hi).1 (he.symm ▸ (hg₂.2 j hj).1))
    have hr : inside (central A U (unionV I L) φ) (unionV (central A U I f) (central A U L g)) := by
      rintro i ⟨hi|hi,h⟩
      · exact .inl ⟨hi,by rwa [h₁ i hi] at h⟩
      exact .inr ⟨hi,by rwa [h₂ i hi] at h⟩
    refine ⟨χ,fun i j hi hj => hχ _ _ (hr i hi) (hr j hj),?_⟩
    intro i hi
    rcases hr i hi with hi'|hi'
    · rw [r₁ i hi'];unfold slot;rw [h₁ i hi'.1]
      exact ⟨.inl (hg₁.2 _ hi').1,(hg₁.2 _ hi').2⟩
    rw [r₂ i hi'];unfold slot;rw [h₂ i hi'.1]
    exact ⟨.inr (hg₂.2 _ hi').1,(hg₂.2 _ hi').2⟩
  intro χ hχ
  have h₃ := slotAt hχ (fun i hi => Or.inl hi) h₁
  have h₄ := slotAt hχ (fun i hi => Or.inr hi) h₂
  have h₅ : apart (unionV K (anchorsUsed A I χ)) (unionV O (anchorsUsed A L χ)) := by
    rintro x (hx|hx) (hy|hy)
    · exact hk _ hx hy
    · exact hc _ (.inl hx) (anchorsUsedIn h₄ _ hy)
    · exact hc _ (.inr hy) (anchorsUsedIn h₃ _ hx)
    exact anchorsUsedApart ha hχ hh _ hx hy
  apply ((hf.pack _ h₃).append (hg.pack _ h₄) h₅).mono
  unfold inside unionV anchorsUsed
  grind

end
end MixedForest
