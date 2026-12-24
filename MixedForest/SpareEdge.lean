import MixedForest.BatchSeat

/-! # Contact restrictions forced by an unused representative edge -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Z : VSet n}

structure ExtraEdge (G : Graph n) (Z B : VSet n) (k t : Nat) : Prop
    extends BatchSeat G Z B (k+1) (t+1) where
  spare : ∃ x y, vacant Z B x ∧ vacant Z B y ∧ adj G x y

theorem ExtraEdge.close (h : ExtraEdge G Z B k t)
    (hp : Packs G S (threes (k+2))) (hr : Tiles G T (twos t))
    (hi : inside S (unionV Z B)) (hj : inside T Z) (hd : apart S T) : False := by
  obtain ⟨x,y,hx,hy,ha⟩ := h.spare
  have hh : apart (verts [x,y]) T := by
    intro v hv ht
    have hw : vacant Z B v := by simp [verts] at hv;grind
    exact hw (.inl (hj _ ht))
  have hD : apart S (unionV (verts [x,y]) T) := by
    rintro v hv (ht|ht)
    · have hw : vacant Z B v := by simp [verts] at ht;grind
      exact hw (hi _ hv)
    exact hd _ hv ht
  apply h.blocked
  rw [twos_step]
  exact (hp.append (Packs.cons (exactSupport (pathOfAdj ha)) rfl hr.1 hh) hD).inAll

theorem ExtraEdge.ownPair (h : ExtraEdge G Z B k t) (hx : Z x) (ha : Z a) (he : adj G x a)
    (hr : Tiles G (diffV Z (verts [x,a])) (twos (t+1))) (hy : Z y) (hf : adj G x y) : y=a := by
  apply Classical.byContradiction;intro hne
  have hxy := adjNe hf
  have hy' : diffV Z (verts [x,a]) y := ⟨hy,by simp [verts,hxy.symm,hne]⟩
  obtain ⟨b,hb,hj,ht⟩ := hr.pairAt hy'
  have hp := exactSupport (path3 ha hx hy (adjSym he) hf (Ne.symm hne))
  have hi := (path3 ha hx hy (adjSym he) hf (Ne.symm hne)).2.2.1
  have hh := Packs.cons hp (k:=3) rfl h.right.1 (fun _ hv => h.sep _ (hi _ hv))
  rw [← threes_step] at hh
  refine h.close hh ht (fun _ hv => Or.imp (hi _) id hv)
    (fun _ ht => ht.1.1) ?_
  rintro v (hv|hv) ⟨⟨h₁,h₂⟩,h₃⟩
  · simp [verts] at hv h₂ h₃;grind
  exact h.sep _ h₁ hv

theorem ExtraEdge.links (h : ExtraEdge G Z B k t) (ht : memberTriple G B (k+1) a b z)
    (hu : verts [a,b,z] u) (hv : verts [a,b,z] v) (hne : u≠v)
    (hx : Z x) (ha : Z p) (he : adj G x p)
    (hr : Tiles G (diffV Z (verts [x,p])) (twos (t+1)))
    (hu' : adj G u x) (hy : Z y) (hv' : adj G v y) : verts [x,p] y := by
  apply Classical.byContradiction;intro hny
  obtain ⟨q,hq,hj,hs⟩ := hr.pairAt ⟨hy,hny⟩
  have huB := ht.1.2.2.1 _ hu
  have hvB := ht.1.2.2.1 _ hv
  have huZ : ¬Z u := fun h' => h.sep _ h' huB
  have hvZ : ¬Z v := fun h' => h.sep _ h' hvB
  have hp₁ := exactSupport (path3 (S:=allV n) trivial trivial trivial hu' he
    (show u≠p by grind))
  have hp₂ := exactSupport (path3 (S:=allV n) trivial trivial trivial hv' hj
    (show v≠q from fun h' => hvZ (h'.symm ▸ hq.1)))
  let D := diffV B (verts [a,b,z])
  have h1 : apart (verts [v,y,q]) D := by
    rintro i hi ⟨hiB,hno⟩
    have hnot : ¬Z i := fun h' => h.sep _ h' hiB
    have hqZ := hq.1
    simp [verts] at hi;grind
  have h2 : apart (verts [u,x,p]) (unionV (verts [v,y,q]) D) := by
    rintro i hi (hh|⟨hiB,hno⟩)
    · have hqZ := hq.1
      have hq' := hq.2
      simp [verts] at hi hh hny hq';grind
    have hnot : ¬Z i := fun h' => h.sep _ h' hiB
    simp [verts] at hi;grind
  have hp := Packs.cons hp₁ (k:=3) rfl (Packs.cons hp₂ (k:=3) rfl ht.2.1 h1) h2
  change Packs G (unionV (verts [u,x,p]) (unionV (verts [v,y,q]) D)) (threes (k+2)) at hp
  refine h.close hp hs ?_ (fun _ ht => ht.1.1) ?_
  · rintro i (hi|hi|hi)
    · simp [verts] at hi;unfold unionV;grind
    · have := hq.1;simp [verts] at hi;unfold unionV;grind
    exact .inr hi.1
  rintro i (hi|hi|hi) ⟨⟨h₁,h₂⟩,h₃⟩
  · simp [verts] at hi h₂;grind
  · simp [verts] at hi h₃;grind
  exact h.sep _ h₁ hi.1

theorem ExtraEdge.contactCost (h : ExtraEdge G Z B k (t+1)) :
    contacts G Z B ≤ (k+1)*card Z := by
  rw [contacts_comm]
  apply h.right.contactsPerTriple (fun _ hb hz => h.sep _ hz hb)
  intro a b z ht
  have ha : apart (verts [a,b,z]) Z := fun _ hv hz => h.sep _ hz (ht.1.2.2.1 _ hv)
  by_cases hv : ∀ u, verts [a,b,z] u → card (into G Z u) ≤ 2
  · have hi := contactsMax ha hv
    rw [cardList ht.1.2.1] at hi
    have := h.count.1
    change contacts G (verts [a,b,z]) Z ≤ card Z
    change contacts G _ _ ≤ 2*3 at hi
    omega
  obtain ⟨u,hu,hd⟩ : ∃ u, verts [a,b,z] u ∧ 2 < card (into G Z u) :=
    Classical.byContradiction fun hh => hv fun u hu => Nat.le_of_not_gt fun h' => hh ⟨u,hu,h'⟩
  apply contacts_hub (a:=u) ha
  intro v x hv hx hvt
  obtain ⟨p,hp,he,hr⟩ := h.left.pairAt hx
  apply Classical.byContradiction;intro hne
  have hi : inside (into G Z u) (verts [x,p]) :=
    fun _ hy => h.links ht hv hu hne hx hp he hr hvt hy.1 hy.2
  have hh := cardMono hi
  rw [cardList (by simp [adjNe he])] at hh
  exact Nat.not_lt_of_ge hh hd


theorem ExtraEdge.vertexCost (h : ExtraEdge G Z B k t) (hx : Z x) :
    deg G x ≤ card (into G B x)+1 := by
  obtain ⟨a,ha,he,hr⟩ := h.left.pairAt hx
  have hi : inside (without (neighbors G x) a) (into G B x) := by
    intro v hv
    have h₁ : ¬Z v := fun hz => hv.2 (h.ownPair hx ha he hr hz hv.1)
    exact ⟨Classical.byContradiction fun hb => h.offMatching _ _ (vacant_set.mpr ⟨h₁,hb⟩)
      hx (adjSym hv.1),hv.1⟩
  rw [deg,←removeOneCard (show neighbors G x a from he)]
  exact Nat.add_le_add_right (cardMono hi) _

theorem ExtraEdge.saturation (h : ExtraEdge G Z B k (t+1))
    (hd : ∀ v, k+2 ≤ deg G v) (hx : Z x) : deg G x=k+2 := by
  have hc (v) (hv : Z v) : k+1 ≤ card (into G B v) :=
    by have := hd v;have := h.vertexCost hv;omega
  have he := contactsAt h.sep hc h.contactCost hx
  have := h.vertexCost hx
  have := hd x
  omega

theorem threeRows (h : 3 ≤ card Z) (x : Fin n) (h' : 4 ≤ card Z ∨ ¬Z x) :
    ∃ A, card A=3 ∧ inside A Z ∧ ¬A x := by
  have h1 : 3 ≤ card (without Z x) := by
    by_cases hx : Z x
    · have := removeOneCard hx;have := h'.resolve_right (fun hh => hh hx);omega
    rw [show without Z x=Z by funext;apply propext;unfold without;grind]
    exact h
  obtain ⟨u,hu⟩ := cardPos (S:=without Z x) (by omega)
  have h2 := removeOneCard hu
  obtain ⟨v,w,hv,hw,hne⟩ := twoVerts (A:=without (without Z x) u) (by omega)
  refine ⟨verts [u,v,w],?_,?_,?_⟩
  · rw [cardList (by simp [hne,Ne.symm hv.2,Ne.symm hw.2])];rfl
  · intro i hi;simp [verts] at hi;rcases hi with rfl|rfl|rfl
    · exact hu.1
    · exact hv.1.1
    · exact hw.1.1
  simp [verts,Ne.symm hu.2,Ne.symm hv.1.2,Ne.symm hw.1.2]

theorem universalTriple (hr : rep c G) (hx : n ≤ deg G x+1)
    (hs : 4 ≤ card Z) (hd : ∀ u, Z u → deg G u≤k+1)
    (hk : antiRamsey (n-4) J + (n-1) + 3*k < UsesColors c) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨A,ha,hi,hxo⟩ := threeRows (Z:=Z) (by omega) x (.inl hs)
  let U := without (allV n) x
  have hi' : inside A U := fun v hv => ⟨trivial,fun e => hxo (e ▸ hv)⟩
  have hfull := fullOfDegree (G:=G) (S:=allV n) (x:=x) trivial
    (by rwa [ambientDegree,cardAll])
  have had (v) (hv : A v) : adj G x v :=
    hfull.2 _ trivial (Ne.symm (hi' v hv).2)
  have hA : inside A (into G (outside (diffV U A)) x) :=
    fun _ hv => ⟨fun hh => hh.2 hv,had _ hv⟩
  apply addProtectedCenter (S:=diffV U A) hr.1 (fun h => h.1.2 rfl)
    (Nat.le_trans (Nat.le_of_eq ha.symm) (cardMono hA))
  have hD : ∀ v, A v → degreeIn G U v ≤ k := by
    intro v hv
    have he := eraseDegree G (S:=allV n) (x:=x) (y:=v) trivial trivial (hi' _ hv).2
    rw [ambientDegree,ite_eq_left (had _ hv)] at he
    have := hd _ (hi _ hv);unfold U;omega
  have he := eraseMany hi' hD
  have he' := eraseCount G (allV n) x
  rw [countAllEdges,repSize hr,ambientDegree] at he'
  have h1 := lessOrder G x
  have h2 := removeOneCard (X:=allV n) (x:=x) trivial
  rw [cardAll] at h2
  have h3 := cardSubtract hi'
  rw [ha] at he
  unfold U at *
  rw [show card (diffV (without (allV n) x) A)=n-4 by omega]
  omega

end
end MixedForest
