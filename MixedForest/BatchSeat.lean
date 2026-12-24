import MixedForest.PairTiles

/-! # A starter leaving room for one more triple -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Z : VSet n}

theorem Packs.inAll (h : Packs G S F) : Packs G (allV n) F :=
  h.mono (fun _ _ => trivial)

theorem Packs.support (h : Packs G S F) : ∃ T, Tiles G T F := by
  obtain ⟨ps,hp,_,hg⟩ := h
  exact ⟨verts ps.flatten,⟨ps,hp,fun _ h => h,hg⟩,(copyLength hp).symm⟩

structure BatchSeat (G : Graph n) (Z B : VSet n) (k t : Nat) : Prop where
  left : Tiles G Z (twos (t+1))
  right : Tiles G B (threes k)
  sep : apart Z B
  blocked : ¬Packs G (allV n) (threes (k+1) ++ twos t)

def vacant (Z B : VSet n) := outside (unionV Z B)

theorem vacant_set : vacant Z B x ↔ ¬Z x ∧ ¬B x := not_or

theorem BatchSeat.count (h : BatchSeat G Z B k t) :
    card Z=2*(t+1) ∧ card B=3*k ∧ card (vacant Z B)+2*(t+1)+3*k=n := by
  have h1 := h.left.2
  have h2 := h.right.2
  rw [twosSum] at h1;rw [threesSum] at h2
  have he := partCardSplit h.sep (show ∀ x,unionV Z B x ↔ Z x ∨ B x from fun _ => Iff.rfl)
  have hh := cardOutside (unionV Z B)
  unfold vacant;omega

theorem BatchSeat.offMatching (h : BatchSeat G Z B k t) :
    noCross G (vacant Z B) Z := by
  intro x a hx ha had
  obtain ⟨b,hb,hab,ht⟩ := h.left.pairAt ha
  have ⟨hx₁,hx₂⟩ := vacant_set.mp hx
  have hp := exactSupport (path3 (S:=allV n) trivial trivial trivial had hab (by grind))
  have hh : apart (verts [x,a,b]) B := by
    intro i hi hi'; simp [verts] at hi;have := fun hh => h.sep i hh hi'
    grind
  have hb' := Packs.cons hp (k:=3) rfl h.right.1 hh
  have hd : apart (unionV (verts [x,a,b]) B) (diffV Z (verts [a,b])) := by
    rintro i (hi|hi) ⟨hu,hv⟩
    · simp [verts] at hi hv;grind
    exact h.sep _ hu hi
  apply h.blocked
  rw [threes_step]
  exact (hb'.append ht.1 hd).inAll

theorem BatchSeat.noMore (h : BatchSeat G Z B k t)
    (hn : ¬Packs G (allV n) (batch k (t+2))) : noCross G (vacant Z B) (vacant Z B) := by
  intro x y hx hy had
  apply hn
  rw [batch_step]
  have hh := h.left.1.append h.right.1 h.sep
  apply (Packs.cons (exactSupport (pathOfAdj had)) rfl hh ?_).inAll
  intro v hv hh';simp [verts] at hv;unfold vacant outside at *;grind

theorem BatchSeat.singleTouch (h : BatchSeat G Z B (k+1) t)
    (hn : ¬Packs G (allV n) (batch (k+1) (t+2)))
    (ht : memberTriple G B (k+1) a b z)
    (hx : vacant Z B x) (hy : vacant Z B y) (hne : x≠y)
    (hp : verts [a,b,z] p) (hq : verts [a,b,z] q) (he : adj G x p) (hf : adj G y q) :
    p=b := by
  apply Classical.byContradiction;intro hpb
  have hx' := vacant_set.mp hx
  have hy' := vacant_set.mp hy
  have hn' := forkExchange ht.1 hx'.2 hy'.2 hne (by simp [verts] at hp;grind) hq hf
  have hD : apart (unionV (verts [a,b,z]) (verts [x,y])) (diffV B (verts [a,b,z])) := by
    rintro i (hi|hi) ⟨hh,ht⟩
    · exact ht hi
    simp [verts] at hi;grind
  have ha : apart Z (unionV (unionV (verts [a,b,z]) (verts [x,y])) (diffV B (verts [a,b,z]))) := by
    rintro i hi ((ht'|ht')|ht')
    · exact h.sep _ hi (ht.1.2.2.1 _ ht')
    · simp [verts] at ht';grind
    exact h.sep _ hi ht'.1
  have hi := (h.left.1.append (hn'.append ht.2.1 hD) ha).inAll
  apply hn
  rw [batch_step,batch,threes_step]
  apply hi.perm
  exact (List.perm_append_comm.trans (List.Perm.cons _ List.perm_append_comm))

theorem BatchSeat.few (h : BatchSeat G Z B (k+1) t)
    (hn : ¬Packs G (allV n) (batch (k+1) (t+2))) :
    contacts G (vacant Z B) B ≤ (k+1)*max 3 (card (vacant Z B)) := by
  rw [contacts_comm]
  apply h.right.contactsPerTriple (fun _ hv hw => hw (.inr hv))
  intro a b z ht
  have hd : apart (verts [a,b,z]) (vacant Z B) :=
    fun _ hv hw => hw (.inr (ht.1.2.2.1 _ hv))
  by_cases hc : ∀ p x, verts [a,b,z] p → vacant Z B x → adj G p x → p=b
  · exact Nat.le_trans (contacts_hub hd hc) (Nat.le_max_right _ _)
  obtain ⟨p,x,hp,hx,he,hpb⟩ :
      ∃ p x, verts [a,b,z] p ∧ vacant Z B x ∧ adj G p x ∧ p≠b := Classical.byContradiction
    fun hn => hc fun p x hp hx he => Classical.byContradiction fun hn' => hn ⟨p,x,hp,hx,he,hn'⟩
  rw [contacts_comm]
  apply Nat.le_trans (contacts_hub (G:=G) (a:=x) (fun _ h1 h2 => hd _ h2 h1) ?_)
  · rw [cardList ht.1.2.1];exact Nat.le_max_left 3 _
  intro y q hy hq hf
  exact Classical.byContradiction fun hne =>
    hpb (h.singleTouch hn ht hx hy (Ne.symm hne) hp hq (adjSym he) hf)


theorem BatchSeat.more (h : BatchSeat G Z B (k+1) t)
    (hn : 3*(k+2)+2*t<n) (hd : ∀ v, k+2≤deg G v)
    (hd' : n=3*(k+2)+2*t+1 → ∀ v, 3*(k+2)-3≤deg G v) :
    Packs G (allV n) (batch (k+1) (t+2)) := by
  apply Classical.byContradiction;intro hno
  let U := vacant Z B
  have hc := h.count.2.2
  have hu : 2 ≤ card U := by unfold U;omega
  have hap : apart U B := fun _ hv hb => hv (.inr hb)
  have hdeg : ∀ v, U v → deg G v ≤ card (into G B v) := by
    intro v hv
    apply cardMono
    intro y hy
    refine ⟨Classical.byContradiction fun he => h.noMore hno _ _ hv
      (vacant_set.mpr ⟨fun hh => h.offMatching _ _ hv hh hy,he⟩) hy,hy⟩
  have he := h.few hno
  change contacts G U B ≤ (k+1)*max 3 (card U) at he
  by_cases ht : card U=2
  · have hh := hd' (by unfold U at *;omega)
    have hl := contactsMin (G:=G) hap (k:=3*(k+2)-3)
      fun v hv => Nat.le_trans (hh _) (hdeg _ hv)
    rw [ht] at hl he
    rw [show max 3 2=3 by decide] at he
    omega
  rw [Nat.max_eq_right (show 3≤card U by omega)] at he
  have hl := contactsMin (G:=G) hap (k:=k+2) fun v hv => Nat.le_trans (hd _) (hdeg _ hv)
  rw [Nat.succ_mul (k+1)] at hl
  omega

theorem expandedSeat (hh : Packs G (allV n) (batch k (t+2)))
    (hn : ¬Packs G (allV n) (threes (k+1) ++ twos t)) :
    ∃ Z B x y, BatchSeat G Z B k t ∧ vacant Z B x ∧ vacant Z B y ∧ adj G x y := by
  obtain ⟨S,hS⟩ := hh.support
  rw [batch_step] at hS
  obtain ⟨x,y,_,_,he,h₁⟩ := hS.peelPair
  obtain ⟨Z,B,hZ,hB,hap,hu⟩ := h₁.pairSplit
  refine ⟨Z,B,x,y,⟨hZ,hB,hap,hn⟩,?_,?_,he⟩
  · unfold vacant;rw [←hu];exact fun h => h.2 (by simp [verts])
  unfold vacant;rw [←hu];exact fun h => h.2 (by simp [verts])

end
end MixedForest
