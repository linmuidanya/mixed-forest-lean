import MixedForest.ShortCount

/-! # Reserving two leaves at a chosen center -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Q : VSet n}

theorem addProtectedCenter (hr : rainbow c G) (hx : ¬S x)
    (hdeg : 3 ≤ card (into G (outside S) x))
    (hk : antiRamsey (card S) J < countIn G S) : HasRainbowCopy c (3::J) := by
  let I := colors c (fun e => G e ∧ incident e x)
  have hu : ∀ e, G e → endsIn S e → c e ∉ I := by
    intro e he hs hi
    obtain ⟨f,⟨hf,hg⟩,h⟩ := (memColors _).mp hi
    have := repInject hr hf he h
    subst f
    exact hg.elim (fun h => hx (h ▸ hs.1)) (fun h => hx (h ▸ hs.2))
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
    exact Nat.le_trans hdeg (cardMono (fun v h => ⟨h.2,fun hv => h.1 (hi _ hv)⟩))
  have hh := cardAfter D U
  obtain ⟨u,v,⟨⟨hu,hU'⟩,he⟩,⟨⟨hv,hV'⟩,hf⟩,hne⟩ :=
    twoVerts (A:=diffV D U) (by omega)
  have hed : col c x u ≠ col c x v := fun h => hne (spokeUnique hr hu hv h)
  exact tripleOff hp hc hU' (fun h => hx (hi _ h)) hV'
    (by simp [(adjNe hu).symm,hne,adjNe hv])
    (by rw [colSym];exact hed) (by rw [colSym];exact fun h => he ⟨⟨hu,hU'⟩,h⟩)
    (fun h => hf ⟨⟨hv,hV'⟩,h⟩)



/-- The leaves and the two donors are all available at the same center.
Deleting the center, choose any two of the four after reserving two rows. -/
theorem useDonors (h : Frame G Q B W (k+1) 0) (ht : memberTriple G B (k+1) a b z)
    (hx : W x) (hy : W y) (hne : x≠y) (he : adj G x b) (hf : adj G y b) :
    Frame G Q (diffV B (verts [a,b,z])) (unionV W (verts [a,z])) k 1 := by
  obtain ⟨ha,hb,hz,hab,haz,hbz⟩ := tripleOn ht.1
  let H := verts [a,b,z]
  let D := diffV B H
  let Y := unionV W (verts [a,z])
  have hY : apart Q Y := by
    intro v hv hh;rcases hh with hh|hh
    · exact h.left _ hv hh
    simp [verts] at hh
    exact h.sep _ hv (by grind)
  have hD : apart D Y := by
    intro v hv hh;rcases hh with hh|hh
    · exact h.right _ hv.1 hh
    exact hv.2 (by simp [H,verts];simp [verts] at hh;grind)
  refine ⟨h.four,ht.2,fun _ hq hb => h.sep _ hq hb.1,hY,hD,?_,?_⟩
  · intro v u hv hu
    let L := verts [a,z,x,y]
    have hI : inside L Y := by intro i hi;simp [L,verts] at hi;simp [Y,unionV,verts];grind
    have hB : ∀ i, L i → adj G i b := by
      intro i hi;simp [L,verts] at hi
      have := (headAdj ht.1).1
      have := adjSym (lastAdj ht.1)
      grind
    have hsep := h.right
    have hL : card L=4 := by
      rw [show L=verts [a,z,x,y] from rfl,cardList (by simp;unfold apart at hsep;grind)];rfl
    have hh := cardAfter L (verts [v,u])
    have hc : card (verts [v,u]) ≤ 2 := by
      by_cases he : v=u
      · subst v
        rw [show verts [u,u]=verts [u] by funext;apply propext;simp [verts],cardList (by simp)];change 1≤2;decide
      rw [cardList (by simp [he])];exact Nat.le_refl _
    obtain ⟨i,j,hi,hj,hne⟩ := twoVerts (A:=diffV L (verts [v,u])) (by omega)
    let R := diffV (free v u) (unionV Q D)
    have hr : inside (diffV L (verts [v,u])) R := by
      intro w hw
      have hw' := hI w hw.1
      refine ⟨?_,fun hw => hw.elim (fun hq => hY _ hq hw') (fun hd => hD _ hd hw')⟩
      have := hw.2;simp [verts] at this;exact this
    have hbx : ¬Y b := by
      intro h';rcases h' with h'|h'
      · exact hsep _ hb h'
      simp [verts] at h';grind
    have hbr : R b :=
      ⟨⟨fun e => hbx (e.symm ▸ hv),fun e => hbx (e.symm ▸ hu)⟩,
        fun h' => h'.elim (fun hq => h.sep _ hq hb) (fun hd => hd.2 (by simp [H,verts]))⟩
    exact Packs.single (path3 (hr _ hi) hbr (hr _ hj) (hB i hi.1) (adjSym (hB j hj.1)) hne) rfl
  simpa using h.blocked


theorem donorPrice (h : Frame G Q B W k 1) (hs : inside A W) (ha : card A=3)
    (hb : ¬W b) (hU : ∀ i, ¬W i → Q i ∨ B i ∨ i=b) :
    size G ≤ countIn G (diffV (without (allV n) b) A) + (n-1) + 3*k := by
  have he := eraseCount G (allV n) b
  rw [countAllEdges] at he
  let S := without (allV n) b
  have h1 : inside A S := fun i hi => ⟨trivial,fun e => hb (e ▸ hs i hi)⟩
  have ht := splitRect G h1
  have h0 : noCross G A A := fun _ _ hi hj => h.sealed _ _ (hs _ hi) (hs _ hj)
  have h2 : contacts G A (diffV S A) ≤ contacts G A B := by
    have hy : ∀ i j, A i → diffV S A j → adj G i j → B j := by
      intro i j hi hj had
      have hw := hs _ hi
      rcases hU j (fun hw' => h.sealed _ _ hw hw' had) with hq|hB|h'
      · exact (h.offFour _ _ hw hq had).elim
      · exact hB
      exact (hj.1.2 h').elim
    apply monoSize
    rintro e ⟨hG,h₃|h₃⟩
    · exact ⟨hG,.inl ⟨h₃.1,hy _ _ h₃.1 h₃.2 (edgeAdj hG)⟩⟩
    exact ⟨hG,.inr ⟨hy _ _ h₃.2 h₃.1 (adjSym (edgeAdj hG)),h₃.2⟩⟩
  have h3 := h.threeCharge hs (Nat.le_of_eq ha)
  rw [contacts_comm G A B] at h2
  have h4 := degree_lt_card G (show allV n b from trivial)
  rw [cardAll] at h4
  rw [h0.insideZero] at ht
  unfold S at *
  omega

theorem preventDonors (h : Frame G Q B W (k+1) 0) (hr : rep c G)
    (hs : ∀ i, ¬W i → Q i ∨ B i)
    (hk : antiRamsey (n-4) (shortOrders (k+1)) + (n-1)+3*k < UsesColors c)
    (hno : ¬HasRainbowCopy c (shortOrders (k+2)))
    (ht : memberTriple G B (k+1) a b z) (hx : W x) (hy : W y)
    (hne : x≠y) (he : adj G x b) (hf : adj G y b) : False := by
  let A := verts [a,z,x]
  let U := without (allV n) b
  let S := diffV U A
  have h' := useDonors h ht hx hy hne he hf
  obtain ⟨ha,hb,hz,hab,haz,hbz⟩ := tripleOn ht.1
  have haa := (headAdj ht.1).1
  have hzz := lastAdj ht.1
  have hl : inside A (unionV W (verts [a,z])) := by
    intro i hi;simp [A,verts] at hi;simp [unionV,verts];grind
  have hu : ¬unionV W (verts [a,z]) b := by simp [unionV,verts,h.right b hb]; grind
  have hc : card A=3 := by
    have h1 : a ≠ x := fun e => h.right _ (e ▸ ha) hx
    have h2 : z ≠ x := fun e => h.right _ (e ▸ hz) hx
    unfold A;rw [cardList (by simp [haz,h1,h2])];rfl
  have hp := donorPrice h' hl hc hu (by
    intro i hi;have hh := hs i (fun hw => hi (.inl hw))
    unfold unionV at hi; simp [diffV,verts] at *; grind)
  have hi : inside A U := fun i h' => ⟨trivial,fun e => hu (e ▸ hl _ h')⟩
  have hv := cardSubtract hi
  have hh := removeOneCard (X:=allV n) (x:=b) trivial
  rw [cardAll] at hh
  have hdeg : inside A (into G (outside S) b) := by
    intro i hA;refine ⟨fun h => h.2 hA,?_⟩
    have := adjSym he;have := adjSym haa;simp [A,verts] at hA;grind
  have hAR : antiRamsey (card S) (shortOrders (k+1)) < countIn G S := by
    rw [repSize hr] at hp
    unfold S;rw [show card (diffV U A)=n-4 by unfold U at *;omega]
    unfold U;omega
  have hcopy := addProtectedCenter hr.1 (x:=b) (S:=S)
    (fun h => h.1.2 rfl) (Nat.le_trans (Nat.le_of_eq hc.symm) (cardMono hdeg)) hAR
  apply hno
  rw [shortOrders,threes_step]
  exact rainbowContain (perm_contained (List.Perm.swap 3 2 _)) hcopy

end
end MixedForest
