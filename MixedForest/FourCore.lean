import MixedForest.EightRows

/-! # Three outsiders around four private vertices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

theorem offReps (hr : rep c G) (L : List Nat)
    (hc : ∀ e, G e → ¬endsIn S e → c e ∈ L) :
    UsesColors c ≤ countIn (EvenForest.discard c G L) S + L.length := by
  have ht := discardLoss hr.1 (allV n) L
  have h : induced (EvenForest.discard c G L) S = EvenForest.discard c G L := by
    funext e
    apply propext
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    exact Classical.byContradiction fun h' => h.2 (hc e h.1 h')
  unfold countIn at *
  rw [inducedUniverse,repSize hr,inducedUniverse] at ht
  rwa [h]

theorem repThreeCharge (h2f : 2 ∈ F) (hs : card S + 3 = F.sum)
    (hl : 3 ≤ card S) (hd : chooseTwo (card S)+4 ≤ countIn G S+card S)
    (ho : OutsideThree S x y z) (hn : ¬HasRainbowCopy c F)
    (hr : rep c G) {L : List Nat} (h1 : col c x y ∈ L) (h2 : col c y z ∈ L)
    (h3 : col c z x ∈ L) :
    UsesColors c ≤ countIn (EvenForest.discard c G L) S + L.length := by
  have aux (a b : Fin n) (ha : ¬ S a) (hne : a ≠ b) (he : adj G a b) : col c a b ∈ L := by
    by_cases hb : S b
    · obtain ⟨hx,hy,hz⟩ := ho.out
      rcases (ho.cover _).mp ha with rfl|rfl|rfl
      · rw [←onePrice hr he hx h2f hl hs hd hn hy hz hx hb ho.yz ⟨ho.xy,ho.zx.symm⟩ (.inr rfl)]
        exact h2
      · rw [←onePrice hr he hy h2f hl hs hd hn hz hx hy hb ho.zx ⟨ho.yz,ho.xy.symm⟩ (.inr rfl)]
        exact h3
      rw [←onePrice hr he hz h2f hl hs hd hn hx hy hz hb ho.xy ⟨ho.zx,ho.yz.symm⟩ (.inr rfl)]
      exact h1
    have hxy := colSym c x y
    have hyz := colSym c y z
    have hzx := colSym c z x
    rcases (ho.cover _).mp ha with rfl|rfl|rfl <;>
      rcases (ho.cover _).mp hb with h|h|h <;> grind
  apply offReps hr
  intro e hg he
  have hne : e.val.1 ≠ e.val.2 := by have := e.property; omega
  rw [edgeCol c e]
  by_cases h : S e.val.1
  · rw [colSym]
    exact aux _ _ (fun ht => he ⟨h,ht⟩) hne.symm (adjSym (edgeAdj hg))
  exact aux _ _ h hne (edgeAdj hg)


theorem traceableFour (hs : card S=4) (he : 4 ≤ countIn G S) : hasPath G S 4 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,x,hx,hi,hj,hl,hk⟩ := pathIndex (G:=G) (S:=S) (by omega) (by rw [hs];exact hn)
  rw [hs] at hk
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp [chooseTwo] at hk <;> omega

theorem tripleFour (hr : rep c G) (h3 : 3 ∈ F)
    (hl : 4 = card S) (hs : card S + 3 = F.sum)
    (hd : 6 ≤ countIn G S)
    (ho : OutsideThree S x y z) (hne : col c x y ≠ col c y z) :
    HasRainbowCopy c F := by
  obtain ⟨R,hR,ha,hb,hc⟩ := prescribedPair hr ho.xy ho.yz hne
  obtain ⟨P,hp,hL⟩ := traceableFour (G:=R) (S:=S) hl.symm (by have := hc S;omega)
  have ht := pathPrepend (pathOfAdj hb) rfl ha trivial
    (by simp [ho.xy,ho.zx.symm])
  apply splitPack hR ht hp _ h3 rfl (by omega)
  intro u hu hv
  exact (ho.cover _).mpr (by simpa using hu) (hp.2.2.1 _ hv)


theorem keepOff (hr : rep c R) {L : List Nat} (ha : a ≠ b) (hh : col c a b ∈ L) (S : VSet n) :
    ∃ H, rep c H ∧ adj H a b ∧ countIn (EvenForest.discard c R L) S ≤ countIn H S := by
  obtain ⟨H,h1,h2,h3⟩ := prescribe hr (L:=[(a,b)]) (by simp [ha]) (by simp)
  refine ⟨H,h1,h2 (a,b) (by simp),?_⟩
  rw [show [(a,b)].map (shade c) = [col c a b] by rfl] at h3
  apply monoSize
  rintro e ⟨⟨he,ht⟩,hx⟩
  exact ⟨h3 _ ⟨he,fun h => ht ((List.mem_singleton.mp h).symm ▸ hh)⟩,hx⟩


theorem fourCoreFinish (hr : rep c G) (h2 : 2 ∈ F) (hl : card S=4)
    (hs : card S + 3 = F.sum) (ho : OutsideThree S x y z)
    (hd : 6 ≤ countIn G S) (hk : 8+spanExtra F ≤ UsesColors c) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro hn
  have hp : chooseTwo (card S)+4 ≤ countIn G S+card S := by
    rw [hl]; change 6+4 ≤ _;omega
  by_cases h3 : 3 ∈ F
  · have h1 : col c x y = col c y z :=
      Classical.byContradiction fun h => hn (tripleFour hr h3 hl.symm hs hd ho h)
    have h2' : col c y z = col c z x :=
      Classical.byContradiction fun h => hn (tripleFour hr h3 hl.symm hs hd ho.rotate h)
    have hc := repThreeCharge h2 hs (by omega) hp ho hn hr (L:=[col c y z])
      (by simp [h1]) (by simp) (by simp [h2'])
    have ht := Nat.le_trans hc (Nat.add_le_add_right (countCap _ _) _)
    rw [hl,List.length_singleton] at ht
    change _ ≤ 6+1 at ht
    omega
  simp only [spanExtra,h3,ite_false] at hk
  let L := [col c x y,col c y z,col c z x]
  have h1 := repThreeCharge h2 hs (by omega) hp ho hn hr (L:=L)
    (by simp [L]) (by simp [L]) (by simp [L])
  change _ ≤ _ + 3 at h1
  have fix (a b d : Fin n) (ht : OutsideThree S a b d) (h : col c a b ∈ L)
      (e : Fin n) (he : S e) : col c d e = col c a b := by
    obtain ⟨R,hR,ha,hg⟩ := keepOff hr ht.xy h S
    obtain ⟨ha',hb',hd'⟩ := ht.out
    have hh : chooseTwo (card S)+4 ≤ countIn R S+card S := by
      rw [hl]; change 6+4 ≤ _; omega
    exact (onePrice hR ha ha' h2 (by omega) hs hh hn ha' hb' hd' he
      ht.xy ⟨ht.zx,ht.yz.symm⟩ (.inl rfl)).symm
  apply hn
  apply threeSpokes hr h2 (by omega) hs ho
  · exact fun _ he => ⟨fix _ _ _ ho.rotate (by simp [L]) _ he,
      fix _ _ _ ho.rotate.rotate (by simp [L]) _ he,fix _ _ _ ho (by simp [L]) _ he⟩
  rw [hl];exact hk


/-- More than a clique on one fewer vertex suffices for a spanning path. -/
theorem denseFreeStart (hs : 4 ≤ card S)
    (he : chooseTwo (card S)+2 ≤ countIn G S+card S) : hasPath G S (card S) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,x,hx,hi,hj,hl,hk⟩ := pathIndex (by omega) hn
  have h1 := twiceChoose (card S)
  have h2 := twiceChoose (card S-i)
  let t := card S - i
  let r := i - 1
  have h3 : t+i = card S := by unfold t;omega
  have h4 : r+1=i := by unfold r;omega
  have h5 : 0 ≤ r * (2*card S-3*i-2) := Nat.zero_le _
  have h6 := congrArg (r*·) (show (2*card S-3*i-2) + (3*i+2) = 2*card S by omega)
  have h7 := congrArg (·*t) h3
  have h8 := congrArg (·*i) h3
  have h9 := congrArg (·*card S) h3
  have h10 := congrArg (·*i) h4
  have h11 := congrArg (·*card S) h4
  have h12 := congrArg (·*2) h4
  change 2 * chooseTwo t + t = t*t at h2
  change _ ≤ chooseTwo t + i*r at hk
  grind

theorem tripleThin (hr : rep c G) (hp : adj G u v) (hu : ¬ S u)
    (hknown : col c x y = col c u v ∨ col c y z = col c u v)
    (h3 : 3 ∈ F)
    (hl : 4 ≤ card S) (hs : card S + 3 = F.sum)
    (hd : chooseTwo (card S)+3 ≤ countIn G S+card S)
    (ho : OutsideThree S x y z) (hne : col c x y ≠ col c y z) :
    HasRainbowCopy c F := by
  obtain ⟨R,hR,ha,hb,hc⟩ := oneBan hr hp hu ho.xy ho.yz hknown hne
  obtain ⟨P,hp,hL⟩ := denseFreeStart (G:=R) (S:=S) hl (by omega)
  have ht := pathPrepend (pathOfAdj hb) rfl ha trivial
    (by simp [ho.xy,ho.zx.symm])
  apply splitPack hR ht hp _ h3 rfl (by omega)
  intro u hu hv
  exact (ho.cover _).mpr (by simpa using hu) (hp.2.2.1 _ hv)



theorem realPrice (hr : rep c R) (hp : adj R u v) (hu : ¬S u)
    (h2 : 2 ∈ F) (hl : 4 ≤ card S) (hs : card S+3=F.sum)
    (hd : chooseTwo (card S)+3 ≤ countIn R S+card S) (hn : ¬HasRainbowCopy c F)
    (ho : OutsideThree S a b x) (hz : S z) (he : adj R x z)
    (hknown : col c a b = col c u v) :
    col c x z = col c u v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨ha,hb,hx⟩ := ho.out
  have hne : col c a b ≠ col c x z := by rw [hknown];exact Ne.symm h
  have hxz : x ≠ z := adjNe he
  obtain ⟨G,hG,he',hk⟩ := prescribe hr (L:=[(a,b),(x,z)])
    (by simp [ho.xy,hxz]) (by simp [shade,hne])
  have ht : countIn R S ≤ countIn G S := by
    apply monoSize
    rintro e ⟨hR,hi⟩
    refine ⟨hk e ⟨hR,?_⟩,hi⟩
    have h1 := offReserved hr hp hu hR hi
    have h2 := offReserved hr he hx hR hi
    simp [shade,hknown,h1,h2]
  obtain ⟨P,hP,hh,ht⟩ := denseStart (G:=G) hz (by omega) (by omega)
  have hsub : inside S (free a b) := by intro v hv; unfold free; grind
  have hq := pathPrepend (pathWiden hP hsub) hh (he' (x,z) (by simp))
    ⟨ho.zx,ho.yz.symm⟩ (fun h => hx (hP.2.2.1 _ h))
  exact hn (pathAndPair hG (he' (a,b) (by simp)) h2 ⟨_,hq,rfl⟩ (by rw [List.length_cons]; omega))

theorem fourWithThree (hr : rep c R) (hp : adj R u v)
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hl : 4 ≤ card S)
    (hs : card S + 3 = F.sum) (ho : OutsideThree S u v x)
    (hd : chooseTwo (card S)+3 ≤ countIn R S+card S) (hk : chooseTwo (card S)+2 ≤ UsesColors c) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hu,hv,hx⟩ := ho.out
  have h1 : col c v x = col c u v := Classical.byContradiction
    (fun h => hn (tripleThin hr hp hu (.inl rfl) h3 hl hs hd ho (Ne.symm h)))
  have h2' : col c x u = col c u v :=
    Classical.byContradiction fun h =>
      hn (tripleThin hr hp hu (.inr rfl) h3 hl hs hd ho.rotate.rotate h)
  have haux (a b : Fin n) (ha : ¬ S a) (hne : a ≠ b) (he : adj R a b) :
      col c a b = col c u v := by
    by_cases hb : S b
    · rcases (ho.cover _).mp ha with rfl|rfl|rfl
      · exact realPrice hr hp hu h2 hl hs hd hn ho.rotate hb he h1
      · exact realPrice hr hp hu h2 hl hs hd hn ho.rotate.rotate hb he h2'
      exact realPrice hr hp hu h2 hl hs hd hn ho hb he rfl
    have := colSym c x u
    have := colSym c v x
    have := colSym c u v
    rcases (ho.cover _).mp ha with rfl|rfl|rfl <;>
      rcases (ho.cover _).mp hb with h|h|h <;> grind
  have hch := offReps (S:=S) hr [col c u v] (by
    intro e he hi
    rw [List.mem_singleton,edgeCol c e]
    have hne := adjNe (edgeAdj he)
    by_cases h : S e.val.1
    · rw [colSym]
      exact haux _ _ (fun h' => hi ⟨h,h'⟩) hne.symm (adjSym (edgeAdj he))
    exact haux _ _ h hne (edgeAdj he))
  have hh := Nat.le_trans hch (Nat.add_le_add_right (countCap _ _) _)
  rw [List.length_singleton] at hh
  omega

theorem spanSevenIso (hr : Reserved c R u v (allV n)) (hs : card (free u v)=5)
    (h2 : 2 ∈ F) (ht : F.sum = 7) (hk : 8+spanExtra F ≤ UsesColors c)
    (hx : free u v x) (hd : degreeIn R (free u v) x=0) :
    HasRainbowCopy c F := by
  let S := without (free u v) x
  have ho : OutsideThree S u v x := by
    refine ⟨adjNe hr.pair,hx.2.symm,hx.1,?_⟩
    intro y;unfold S without free;grind
  have hl : card S=4 := by have := removeOneCard hx;unfold S;omega
  have he := hr.price trivial hx
  rw [eraseCount R (free u v) x] at he
  have hf : 5+spanExtra F ≤ countIn R S := by unfold S;omega
  by_cases ha : 3 ∈ F
  · exact fourWithThree hr.full hr.pair h2 ha (by omega) (by omega) ho
      (by rw [hl]; change 6+3 ≤ _; omega) (by rw [hl];change 6+2 ≤ _;omega)
  apply fourCoreFinish hr.full h2 hl (by omega) ho _ hk
  simp only [spanExtra,ha,ite_false] at hf
  exact hf

end
end MixedForest
