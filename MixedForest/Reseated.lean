import MixedForest.Tiles

/-! # Two simultaneous vacancies in a folded packing -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Q : VSet n} {P : WalkList n}

def shortOrders (k : Nat) := 2 :: threes k

theorem headAdj (hp : pathOn G S (x::y::P)) : adj G x y ∧ pathOn G S (y::P) := by
  obtain ⟨hd,ht⟩ := List.nodup_cons.mp hp.2.1
  obtain ⟨e,he⟩ := getEdge (show x≠y from fun h => hd (by simp [h]))
  exact ⟨⟨e,he,hp.2.2.2 _ (by change e∈pathEdges _;rw [pathEdges];exact List.mem_append_left _ he)⟩,
    by exact ⟨by simp,ht,fun _ h => hp.2.2.1 _ (List.mem_cons_of_mem _ h),fun f hf => hp.2.2.2 _
      (by change f∈pathEdges _;rw [pathEdges];exact List.mem_append_right _ hf)⟩⟩

theorem lastAdj (hp : pathOn G S [x,y,z]) : adj G y z := (headAdj (headAdj hp).2).1

theorem tripleOn (hp : pathOn G S [x,y,z]) : S x ∧ S y ∧ S z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have h := hp.2.1
  simp at h
  exact ⟨hp.2.2.1 x (by simp [verts]),hp.2.2.1 y (by simp [verts]),
    hp.2.2.1 z (by simp [verts]),h.1.1,h.1.2,h.2⟩

theorem useFour (h : Tiles G Q [4]) (ha : inside Q S)
    (hx : S x) (ho : ¬Q x) (hv : Q v) (had : adj G x v) : Packs G S [2,3] := by
  obtain ⟨P,hp,hl,hQ⟩ := h.first (by decide)
  match P with
  | a::b::c::d::[] =>
    obtain ⟨hab,h₁⟩ := headAdj hp
    obtain ⟨hbc,h₂⟩ := headAdj h₁
    have hcd := (headAdj h₂).1
    have hD := hp.2.1
    have ha' := ha a (hp.2.2.1 a (by simp [verts]))
    have ⟨hb,hc,hd,_⟩ := tripleOn (pathWiden h₁ ha)
    rw [←hQ] at hv ho
    simp [verts] at hv ho hD
    rcases hv with rfl|rfl|rfl|rfl
    · exact packsTogether (path2 hx ha' had) (path3 hb hc hd hbc hcd (by grind))
        (by unfold apart verts;simp;grind) rfl rfl
    · exact packsTogether (path2 hc hd hcd) (path3 hx hb ha' had (adjSym hab) (by grind))
        (by unfold apart verts;simp;grind) rfl rfl
    · exact packsTogether (path2 ha' hb hab) (path3 hx hc hd had hcd (by grind))
        (by unfold apart verts;simp;grind) rfl rfl
    · exact packsTogether (path2 hd hx (adjSym had)) (path3 ha' hb hc hab hbc (by grind))
        (by unfold apart verts;simp;grind) rfl rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl

/-- The last t triples can be placed so that any two rows remain unused.
The t = 0 and t = 1 instances serve respectively before and after freeing
the two ends of a selected triple. -/
structure Frame (G : Graph n) (Q B W : VSet n) (k t : Nat) : Prop where
  four : Tiles G Q [4]
  rest : Tiles G B (threes k)
  sep : apart Q B
  left : apart Q W
  right : apart B W
  extra : ∀ x y, W x → W y → Packs G (diffV (free x y) (unionV Q B)) (threes t)
  blocked : ¬Packs G (allV n) (shortOrders (k+t+1))

theorem Frame.simplify (h : Frame G Q B W k t) (hx : W x) (hy : W y) :
    ¬Packs G (unionV (unionV Q B) (verts [x,y])) (shortOrders (k+1)) := by
  intro hp
  have hx' := h.extra x y hx hy
  have hu : apart (unionV (unionV Q B) (verts [x,y])) (diffV (free x y) (unionV Q B)) := by
    intro v hv ht
    rcases hv with hv|hv
    · exact ht.2 hv
    simp [verts] at hv
    exact hv.elim ht.1.1 ht.1.2
  have he := (hp.append hx' hu).mono (T:=allV n) (fun _ _ => trivial)
  apply h.blocked
  rw [show k+t+1=k+1+t by omega,shortOrders,threes_add];exact he

theorem Frame.sealed (h : Frame G Q B W k t) : noCross G W W := by
  intro x y hx hy had
  have hs : Packs G Q [3] := by
    obtain ⟨P,hp,hl,_⟩ := h.four.first (by decide)
    exact Packs.fromLong (k:=4) ⟨_,hp,hl⟩ (by decide) (by decide)
  have ht := hs.append h.rest.1 h.sep
  have hv : apart (verts [x,y]) (unionV Q B) := by
    intro v hv hv'
    have hw : W v := by simp [verts] at hv;grind
    exact hv'.elim (fun hv => h.left _ hv hw) (fun hv => h.right _ hv hw)
  apply h.simplify hx hy
  rw [shortOrders,threes_step]
  have hp := Packs.cons (exactSupport (pathOfAdj had)) rfl ht hv
  exact hp.mono fun _ h => Or.symm h

theorem Frame.offFour (h : Frame G Q B W k t) : noCross G W Q := by
  intro x v hx hv had
  have hs := useFour h.four (S:=unionV Q (verts [x,x])) (fun _ h => .inl h)
    (Or.inr (by simp [verts])) (fun hv => h.left _ hv hx) hv had
  have ha : apart (unionV Q (verts [x,x])) B := by
    intro i hi hb
    rcases hi with hi|hi
    · exact h.sep _ hi hb
    simp [verts] at hi;subst i;exact h.right _ hb hx
  apply h.simplify hx hx
  rw [shortOrders,threes_step]
  exact (hs.append h.rest.1 ha).mono (by unfold inside unionV;grind)


theorem Frame.blockExchange (h : Frame G Q B W (k+1) t)
    (ht : memberTriple G B (k+1) a b z) (hx : W x) (hy : W y) :
    ¬Packs G (unionV (verts [a,b,z]) (verts [x,y])) [2,3] := by
  intro hp
  have hs : Packs G Q [3] := by
    obtain ⟨P,hp,hl,_⟩ := h.four.first (by decide)
    exact Packs.fromLong (k:=4) ⟨_,hp,hl⟩ (by decide) (by decide)
  have hD := hs.append ht.2.1 (fun _ hq hb => h.sep _ hq hb.1)
  have hA := ht.1.2.2.1
  have ha : apart (unionV (verts [a,b,z]) (verts [x,y]))
      (unionV Q (diffV B (verts [a,b,z]))) := by
    intro v hv hv'
    rcases hv with hv|hv
    · exact hv'.elim (fun hq => h.sep _ hq (hA _ hv)) (fun hd => hd.2 hv)
    have hw : W v := by simp [verts] at hv;grind
    exact hv'.elim (fun hq => h.left _ hq hw) (fun hd => h.right _ hd.1 hw)
  apply h.simplify hx hy
  rw [shortOrders,threes_step,threes_step]
  apply (hp.append hD ha).mono
  intro v hv
  rcases hv with (hv|hv)|(hv|hv)
  · exact .inl (.inr (hA v hv))
  · exact .inr hv
  · exact .inl (.inl hv)
  exact .inl (.inr hv.1)

theorem forkExchange (hp : pathOn G B [a,b,z]) (hx : ¬B x) (hy : ¬B y)
    (hne : x ≠ y) (hf : adj G x a ∨ adj G x z)
    (hq : verts [a,b,z] q) (he : adj G y q) :
    Packs G (unionV (verts [a,b,z]) (verts [x,y])) [2,3] := by
  obtain ⟨ha,hb,hz,hab,haz,hbz⟩ := tripleOn hp
  have h1 := (headAdj hp).1
  have h2 := lastAdj hp
  let A := unionV (verts [a,b,z]) (verts [x,y])
  have ha' : A a := by simp [A,unionV,verts]
  have hb' : A b := by simp [A,unionV,verts]
  have hz' : A z := by simp [A,unionV,verts]
  have hx' : A x := by simp [A,unionV,verts]
  have hy' : A y := by simp [A,unionV,verts]
  simp [verts] at hq
  rcases hf with hf|hf <;> rcases hq with rfl|rfl|rfl
  · exact packsTogether (path2 hb' hz' h2) (path3 hx' ha' hy' hf (adjSym he) hne)
      (by unfold apart verts;simp;grind) rfl rfl
  · exact packsTogether (path2 hx' ha' hf) (path3 hy' hb' hz' he h2 (by grind))
      (by unfold apart verts;simp;grind) rfl rfl
  · exact packsTogether (path2 hx' ha' hf) (path3 hy' hz' hb' he (adjSym h2) (by grind))
      (by unfold apart verts;simp;grind) rfl rfl
  · exact packsTogether (path2 hx' hz' hf) (path3 hy' ha' hb' he h1 (by grind))
      (by unfold apart verts;simp;grind) rfl rfl
  · exact packsTogether (path2 hx' hz' hf) (path3 hy' hb' ha' he (adjSym h1) (by grind))
      (by unfold apart verts;simp;grind) rfl rfl
  exact packsTogether (path2 ha' hb' h1) (path3 hx' hz' hy' hf (adjSym he) hne)
    (by unfold apart verts;simp;grind) rfl rfl

theorem Frame.common (h : Frame G Q B W (k+1) t)
    (ht : memberTriple G B (k+1) a b z) (hx : W x) (hy : W y)
    (hne : x ≠ y) (hp : verts [a,b,z] p) (hq : verts [a,b,z] q)
    (he : adj G x p) (hf : adj G y q) : p=b ∧ q=b := by
  have hx' : ¬B x := fun h' => h.right _ h' hx
  have hy' : ¬B y := fun h' => h.right _ h' hy
  constructor
  · apply Classical.byContradiction;intro hne'
    exact h.blockExchange ht hx hy (forkExchange ht.1 hx' hy' hne
      (by simp [verts] at hp;grind) hq hf)
  apply Classical.byContradiction;intro hne'
  exact h.blockExchange ht hy hx (forkExchange ht.1 hy' hx' hne.symm
    (by simp [verts] at hq;grind) hp he)

theorem Frame.threeCharge (h : Frame G Q B W k t) (hi : inside A W) (ha : card A≤3) :
    contacts G B A ≤ 3*k := by
  cases k with
  | zero => exact h.rest.contactsConstant (fun _ hb ha => h.right _ hb (hi _ ha)) (by
      intro x y z ht
      have h0 := h.rest.2
      have := removeOneCard (tripleOn ht.1).1
      rw [threesSum] at h0;omega)
  | succ k =>
    apply h.rest.contactsConstant (fun _ hb ha => h.right _ hb (hi _ ha))
    intro a b z ht
    have hd : apart (verts [a,b,z]) A := fun v hv h' => h.right _ (ht.1.2.2.1 _ hv) (hi _ h')
    by_cases hc : ∀ p x, verts [a,b,z] p → A x → adj G p x → p=b
    · exact Nat.le_trans (contacts_hub hd hc) ha
    obtain ⟨p,x,hp,hx,he,hpb⟩ :
        ∃ p x, verts [a,b,z] p ∧ A x ∧ adj G p x ∧ p≠b := Classical.byContradiction
      fun hn => hc fun p x hp hx he => Classical.byContradiction fun hn' => hn ⟨p,x,hp,hx,he,hn'⟩
    rw [contacts_comm]
    apply Nat.le_trans (contacts_hub (G:=G) (a:=x) (fun _ h1 h2 => hd _ h2 h1) ?_)
    · rw [cardList ht.1.2.1];exact Nat.le_refl _
    intro y q hy hq hf
    exact Classical.byContradiction fun hn =>
      hpb (h.common ht (hi _ hx) (hi _ hy) (Ne.symm hn) hp hq (adjSym he) hf).1

end
end MixedForest
