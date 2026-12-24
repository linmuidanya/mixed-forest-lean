import MixedForest.OneOdd

/-! # Using an induction copy after coalescing a set of colors -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {L₀ T₀ : List Nat} {P : WalkList n} {ps : List (WalkList n)}

/-- Several colors can be identified on the residual *complete* host.
Only colors of edges in the representative count towards a lower estimate
for the palette after identification. -/
def coalesce (c : Coloring n) (L₀ : List Nat) : Coloring n :=
  fun e => if c e ∈ L₀ then 0 else c e + 1

def oneCommon (L₀ T₀ : List Nat) : Prop :=
  ∀ i j, i ∈ L₀ → j ∈ L₀ → i ∈ T₀ → j ∈ T₀ → i=j

theorem coalescedCopy (hr : rainbow c R)
    (h₁ : ∀ e f, R e → endsIn S e → R f → endsIn S f →
      c e ∈ L₀ → c f ∈ L₀ → c e=c f)
    (hk : antiRamsey (card S) J < countIn R S) :
    ∃ ps, IsCopy J ps ∧ inside (verts ps.flatten) S ∧
      ((ps.flatMap pathEdges).map c).Nodup ∧ oneCommon L₀ ((ps.flatMap pathEdges).map c) := by
  have hR : rainbow (coalesce c L₀) (induced R S) := by
    apply rainbowOf
    intro e f he hf heq
    apply repInject hr he.1 hf.1
    unfold coalesce at heq
    split at heq <;> split at heq <;> first | omega | exact h₁ e f he.1 he.2 hf.1 hf.2 (by assumption) (by assumption)
  have hS : induced (induced R S) S = induced R S := by
    funext e
    apply propext
    simp [induced]
  have hh : antiRamsey (card S) J < countIn (induced R S) S := by
    rw [countIn,hS];exact hk
  obtain ⟨ps,hp,hc,hi⟩ := countCopy hR hh
  refine ⟨ps,hp,hi,mappedDistinct (copyDistinct hp.2) ?_,?_⟩
  · intro e he f hf heq
    apply injectList hc he hf
    simp [coalesce,heq]
  intro i j hi hj hu hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  have h := injectList hc he hf (by simp [coalesce,hi,hj])
  rw [h]

theorem tripleOff (hp : IsCopy J ps) (hc : ((ps.flatMap pathEdges).map c).Nodup)
    (hx : x ∉ ps.flatten) (hy : y ∉ ps.flatten) (hz : z ∉ ps.flatten)
    (hd : [x,y,z].Nodup)
    (he : col c x y ≠ col c y z)
    (hi : col c x y ∉ (ps.flatMap pathEdges).map c)
    (hj : col c y z ∉ (ps.flatMap pathEdges).map c) :
    HasRainbowCopy c (3::J) := by
  refine ⟨[x,y,z]::ps,⟨by simp [hp.1],?_⟩,?_⟩
  · simp [hx,hy,hz,hp.2,show x ≠ y ∧ x ≠ z ∧ y ≠ z by simpa [and_assoc] using hd]
  simp only [List.nodup_cons,List.mem_cons] at hd
  simp [pathEdges,pairList c (show x ≠ y by grind),pairList c (show y ≠ z by grind),he,hi,hj,hc]

def vivid (c : Coloring n) (x y z : Fin n) : Prop :=
  [col c x y,col c y z,col c x z].Nodup

def withoutThree (x y z : Fin n) : VSet n := fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z

theorem tripleMerged (hr : rainbow c R)
    (hv : vivid c x y z) (hd : [x,y,z].Nodup)
    (h₁ : ∀ e f, R e → endsIn (withoutThree x y z) e → R f → endsIn (withoutThree x y z) f →
      c e ∈ [col c x y,col c y z,col c x z] → c f ∈ [col c x y,col c y z,col c x z] → c e=c f)
    (hk : antiRamsey (card (withoutThree x y z)) J < countIn R (withoutThree x y z)) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨ps,hp,hi,hc,hu⟩ := coalescedCopy hr h₁ hk
  have hx : x ∉ ps.flatten := fun h => (hi _ h).1 rfl
  have hy : y ∉ ps.flatten := fun h => (hi _ h).2.1 rfl
  have hz : z ∉ ps.flatten := fun h => (hi _ h).2.2 rfl
  simp [vivid] at hv
  simp at hd
  by_cases h1 : col c x y ∈ (ps.flatMap pathEdges).map c
  · apply tripleOff hp hc hy hz hx (by simp;grind) <;> try rw [colSym c z x]
    · grind
    · exact fun h => hv.1.1 (hu _ _ (by simp) (by simp) h1 h)
    exact fun h => hv.1.2 (hu _ _ (by simp) (by simp) h1 h)
  by_cases h2 : col c y z ∈ (ps.flatMap pathEdges).map c
  · apply tripleOff hp hc hy hx hz (by simp;grind) <;> try rw [colSym c y x]
    · grind
    · exact h1
    exact fun h => hv.2 (hu _ _ (by simp) (by simp) h2 h)
  exact tripleOff hp hc hx hy hz (by simp;grind) hv.1.1 h1 h2


theorem spokeUnique (hr : rainbow c G) (ha : adj G x y) (hb : adj G x z)
    (he : col c x y = col c x z) : y=z := by
  obtain ⟨e,hy,hye⟩ := ha
  obtain ⟨f,hz,hzf⟩ := hb
  have hm : e=f := repInject hr hye hzf ((eqCol c hy).trans (he.trans (eqCol c hz).symm))
  subst f
  rcases pairVertices hy with h|h <;> rcases pairVertices hz with k|k <;> grind

theorem absentAway (hr : rainbow c G) (ha : adj G x y) (ho : ¬ S x)
    {e : Edge n} (he : G e) (hs : endsIn S e) : c e ≠ col c x y := by
  obtain ⟨f,hf,hg⟩ := ha
  intro h
  have h' := repInject hr he hg (h.trans (eqCol c hf).symm)
  subst f
  rcases pairVertices hf with h|h
  · exact ho (h.1 ▸ hs.1)
  exact ho (h.2 ▸ hs.2)

/-- Center deletion with the colors of all the chosen spokes identified.
The copy on the remaining vertices uses at most one of those colors. -/
theorem addCenter (hr : rainbow c G) (hdeg : J.sum+3 ≤ deg G x)
    (hk : antiRamsey (n-1) J < countIn G (without (allV n) x)) :
    HasRainbowCopy c (3::J) := by
  let S := without (allV n) x
  let I := colors c (fun e => G e ∧ incident e x)
  have hx : ¬S x := fun h => h.2 rfl
  have hu : ∀ e, G e → endsIn S e → c e ∉ I := by
    intro e he hs hi
    obtain ⟨f,⟨hf,hg⟩,h⟩ := (memColors _).mp hi
    have := repInject hr hf he h
    subst f
    exact hg.elim (fun h => hx (h ▸ hs.1)) (fun h => hx (h ▸ hs.2))
  have hs := removeOneCard (X:=allV n) (x:=x) trivial
  rw [cardAll] at hs
  rw [show n-1=card S by unfold S;omega] at hk
  obtain ⟨ps,hp,hi,hc,ht⟩ := coalescedCopy (L₀:=I) hr
    (fun e _ he hs _ _ hb => (hu e he hs hb).elim) hk
  let D := diffV (neighbors G x) (verts ps.flatten)
  let U : VSet n := fun a => D a ∧ col c x a ∈ (ps.flatMap pathEdges).map c
  have hI (y : Fin n) (ha : adj G x y) : col c x y ∈ I := by
    obtain ⟨e,he,hg⟩ := ha
    exact (memColors _).mpr ⟨e,⟨hg,(pairEnds he).1⟩,eqCol c he⟩
  have hU : card U ≤ 1 := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨u,v,ha,hb,hneq⟩ := twoVerts (A:=U) h
    exact hneq (spokeUnique hr ha.1.1 hb.1.1
      (ht _ _ (hI u ha.1.1) (hI v hb.1.1) ha.2 hb.2))
  have hcD : 3 ≤ card D := by
    have hh := cardAfter (neighbors G x) (verts ps.flatten)
    rw [copyLength hp] at hh
    unfold D
    unfold deg at hdeg
    omega
  have hh := cardAfter D U
  obtain ⟨u,v,⟨⟨hu,hU'⟩,he⟩,⟨⟨hv,hV'⟩,hf⟩,hne⟩ :=
    twoVerts (A:=diffV D U) (by omega)
  have hed : col c x u ≠ col c x v := fun h => hne (spokeUnique hr hu hv h)
  exact tripleOff hp hc hU' (fun h => hx (hi _ h)) hV'
    (by simp [(adjNe hu).symm,hne,adjNe hv])
    (by rw [colSym];exact hed) (by rw [colSym];exact fun h => he ⟨⟨hu,hU'⟩,h⟩)
    (fun h => hf ⟨⟨hv,hV'⟩,h⟩)


theorem threeOrder (hd : [x,y,z].Nodup) :
    card (withoutThree x y z)+3=n := by
  have hd' := hd
  simp at hd'
  have hh : withoutThree x y z = without (free y z) x := by
    funext w;apply propext;simp [withoutThree,without,free,and_comm]
  rw [hh]
  have hq := removeOneCard (X:=free y z) (x:=x) hd'.1
  have := free_card hd'.2
  omega

theorem vividNodup (hv : vivid c x y z) : [x,y,z].Nodup := by
  simp [vivid] at hv
  simp
  have := colSym c y x
  grind

theorem triangleBudget (hr : rainbow c R) (hv : vivid c x y z)
    (ha : ¬HasRainbowCopy c (3::J)) :
    countIn R (withoutThree x y z) ≤ antiRamsey (n-3) J + 2 := by
  have hd := vividNodup hv
  have ht := threeOrder hd
  have h := discardLoss hr (withoutThree x y z) [col c x y,col c y z]
  simp only [List.length_cons,List.length_nil] at h
  apply Nat.le_of_not_gt
  intro hgt
  apply ha
  apply tripleMerged (rainbowSub hr (H:=EvenForest.discard c R [col c x y,col c y z])
    (fun _ h => h.1)) hv hd
  · intro e f he _ hf _ h1 h2
    have h3 := he.2
    have h4 := hf.2
    simp at h1 h2 h3 h4
    grind
  rw [show card (withoutThree x y z)=n-3 by omega]
  omega

theorem triangleSpokes (hr : rainbow c R) (hv : vivid c x y z)
    (ha : ¬HasRainbowCopy c (3::J)) (he : adj R x y) (hf : adj R y z) :
    countIn R (withoutThree x y z) ≤ antiRamsey (n-3) J := by
  have hd := vividNodup hv
  have ht := threeOrder hd
  apply Nat.le_of_not_gt
  intro hgt
  apply ha
  apply tripleMerged hr hv hd
  · intro e f he' hs hf' ht' h1 h2
    have hx : ¬ withoutThree x y z x := fun h => h.1 rfl
    have hy : ¬ withoutThree x y z y := fun h => h.2.1 rfl
    have := absentAway hr he hx he' hs
    have := absentAway hr hf hy he' hs
    have := absentAway hr he hx hf' ht'
    have := absentAway hr hf hy hf' ht'
    simp at h1 h2
    grind
  rw [show card (withoutThree x y z)=n-3 by omega]
  exact hgt

theorem threeDeletion (hd : [x,y,z].Nodup) (G : Graph n) :
    size G + (if adj G x y then 1 else 0) + (if adj G y z then 1 else 0) +
      (if adj G x z then 1 else 0) =
    countIn G (withoutThree x y z) + deg G x + deg G y + deg G z := by
  simp at hd
  let A := without (allV n) x
  let B := without A y
  have hy : A y := ⟨trivial,(Ne.symm hd.1.1)⟩
  have hz : A z := ⟨trivial,(Ne.symm hd.1.2)⟩
  have hb : without B z = withoutThree x y z := by
    funext w
    apply propext
    unfold B A without withoutThree allV
    grind
  have h0 := eraseCount G (allV n) x
  have h1 := eraseCount G A y
  have h2 := eraseCount G B z
  have h3 := eraseDegree G (S:=allV n) trivial trivial (Ne.symm hd.1.1)
  have h4 := eraseDegree G (S:=allV n) trivial trivial (Ne.symm hd.1.2)
  have h5 := eraseDegree G hy hz (Ne.symm hd.2)
  rw [degreeIn,inducedUniverse,countAllEdges] at h0
  rw [degreeIn,inducedUniverse] at h3 h4
  rw [hb] at h2
  unfold B at *
  unfold A at *
  omega

end
end MixedForest
