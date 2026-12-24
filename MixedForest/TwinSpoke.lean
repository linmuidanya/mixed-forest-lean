import MixedForest.TripleBase

/-! # Using two exterior origins for a triple and a reserved edge -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


/-- A common core root supplies the triple. Two distinct roots extend a
prescribed-end Hamilton path. Both choices keep the actual edge. -/
theorem twinSpoke (hr : rep c R) (h2 : 2∈J) (hN : card S+1=J.sum)
    (hs : 4 ≤ card S) (hd : chooseTwo (card S) + 4 ≤ countIn R S + card S)
    (h₀ : adj R u v) (hu : ¬S u) (hv : ¬S v)
    (hx : ¬S x) (hy : ¬S y) (ha : S a) (hb : S b)
    (hf : free u v x) (hg : free u v y) (hne : x≠y)
    (h₁ : adj R x a) (h₂ : adj R y b) : HasRainbowCopy c (3::J) := by
  have hm : missing R S ≤ card S-4 := by unfold missing;omega
  have hi : inside S (free u v) := by intro z hz;unfold free;grind
  by_cases he : a=b
  · subst b
    let A := fun z => z=x ∨ z=a ∨ z=y
    have hP : pathOn R A [x,a,y] := path3 (by simp [A]) (by simp [A]) (by simp [A]) h₁ (adjSym h₂) hne
    let B := fun z => z=u ∨ z=v
    have hQ : pathOn R B [u,v] := path2 (by simp [B]) (by simp [B]) h₀
    have hW := eraseCount R S a
    have hw := removeOneCard ha
    have he' := nextChoose (card (without S a))
    rw [hw] at he'
    have hn := usualBound (G:=R) ha
    have hc := denseHamilton (G:=R) (S:=without S a) (by omega) (by unfold missing;omega)
    obtain ⟨z,hz⟩ := cardPos (S:=without S a) (by omega)
    obtain ⟨P,hp,_,hh⟩ := pathOrder hc hz (l:=card (without S a)) (by omega) (by omega)
    have hperm := List.perm_cons_erase h2
    have hj := perm_total hperm
    rw [List.sum_cons] at hj
    have hp' := Packs.cut hp (F:=J.erase 2) (by omega)
    have hap : apart B (without S a) := by intro z;unfold B without;grind
    have hap' : apart A (unionV B (without S a)) := by
      intro z;unfold A unionV B without;unfold free at hf hg;grind
    exact (Packs.cons hP rfl ((Packs.cons hQ rfl hp' hap).perm hperm.symm) hap').rainbowCopy hr
  obtain ⟨P,hp,hh,ht,hL⟩ := oreEnds (G:=R) hs hx ha hb he
    (fun _ _ ha hb hn _ => denseSum hs hm ha hb hn)
  have hQ := pathSnoc (pathWiden hp hi) ht (adjSym h₂) hg (fun h => hy (hp.2.2.1 _ h))
  have hP := pathPrepend hQ (by simp [hh]) h₁ hf
    (fun h => by simp [hne,show x∉P from fun h => hx (hp.2.2.1 _ h)] at h)
  exact pathAndPair hr h₀ (by simp [h2]) ⟨_,hP,rfl⟩ (by simp;omega)

/-- An extra vertex at the core and three vertices on the other side. -/
theorem lowPathSpoke (hr : rep c G) (hN : card S+1=J.sum) (hs : 4 ≤ card S)
    (hd : chooseTwo (card S) + 3 ≤ countIn G S + card S)
    (hx : ¬S x) (ha : S a) (h₁ : adj G x a)
    (hp : hasPath G (without (outside S) x) 3) : HasRainbowCopy c (3::J) := by
  obtain ⟨P,hp,hℓ⟩ := hp
  obtain ⟨Q,hq,hh,ht⟩ := denseStart ha (by omega) hd
  let T := fun z => S z ∨ z=x
  have hQ := pathPrepend (pathWiden hq (T:=T) (fun _ h => .inl h)) hh h₁ (.inr rfl)
    (fun h => hx (hq.2.2.1 _ h))
  apply splitPack hr hp hQ _ (by simp) hℓ (by simp;omega)
  exact fun _ h h' => (hQ.2.2.1 _ h').elim (hp.2.2.1 _ h).1 (hp.2.2.1 _ h).2

theorem adjAfterOne (h : subgraph (EvenForest.discard c G [i]) R) (ha : adj G a b)
    (hc : col c a b ≠ i) : adj R a b := by
  obtain ⟨e,he,hG⟩ := ha
  exact ⟨e,he,h e ⟨hG,by simpa [eqCol c he] using hc⟩⟩


theorem contactExists (h : 0 < contacts G A B) : ∃ x y, A x ∧ B y ∧ adj G x y := by
  apply Classical.byContradiction;intro hn
  have he : noCross G A B := fun x y hx hy h => hn ⟨x,y,hx,hy,h⟩
  rw [he.zero] at h
  omega

theorem crossColors (hr : rainbow c G) (hx : ¬S x) (_hy : ¬S y)
    (_ha : S a) (hb : S b) (hne : x≠y) (h₁ : adj G x a) (h₂ : adj G y b) :
    col c x a ≠ col c y b := by
  obtain ⟨e,he,heG⟩ := h₁
  obtain ⟨f,hf,hfG⟩ := h₂
  intro h
  rw [←eqCol c he,←eqCol c hf] at h
  have := repInject hr heG hfG h
  subst f
  exact ((pairEnds hf).2.2 x (pairEnds he).1).elim hne (fun h => hx (h.symm ▸ hb))

theorem contactOrigin (hp : apart A S) (_hx : A x) (hy : A y) (hne : x≠y)
    (h : 2 ≤ contacts G (without A x) S)
    (hn : ¬0 < contacts G (without (without A x) y) S) :
    2 ≤ card (into G S y) := by
  rw [contacts_step G (B:=without A x) (W:=S) (fun _ h => hp _ h.1) ⟨hy,hne.symm⟩] at h
  omega

theorem contactAfterOne (hr : rainbow c G) (hi : subgraph (EvenForest.discard c G [i]) R)
    (hd : 2≤card (into G S x)) : ∃ a, S a ∧ adj R x a := by
  obtain ⟨a,b,ha,hb,hne⟩ := twoVerts hd
  by_cases h : col c x a=i
  · exact ⟨_,hb.1,adjAfterOne hi hb.2 fun h' => hne (spokeUnique hr ha.2 hb.2 (h.trans h'.symm))⟩
  exact ⟨_,ha.1,adjAfterOne hi ha.2 h⟩

theorem reserveThree (hs : 5 ≤ card (outside S)) (x y z : Fin n) :
    ∃ u v, ¬S u ∧ ¬S v ∧ u≠v ∧ free u v x ∧ free u v y ∧ free u v z := by
  let B := outside S
  have hh (V : VSet n) (a : Fin n) : card V ≤ card (without V a)+1 := by
    by_cases h : V a
    · exact Nat.le_of_eq (removeOneCard h).symm
    have he : V=without V a := by funext b;apply propext;unfold without;grind
    exact Nat.le_succ_of_le (Nat.le_of_eq (congrArg card he))
  have h₁ := hh B x
  have h₂ := hh (without B x) y
  have h₃ := hh (without (without B x) y) z
  change 5 ≤ card B at hs
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=without (without (without B x) y) z) (by omega)
  refine ⟨u,v,hu.1.1.1,hv.1.1.1,hne,?_,?_,?_⟩ <;> unfold free <;> unfold without at hu hv <;> grind


theorem twinSelection (hr : rep c G) (h2 : 2∈J) (hN : card S+1=J.sum)
    (hs : 4 ≤ card S) (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (hL : 5≤card (outside S)) (hpos : 0<contacts G (outside S) S)
    (hh : ∀ x, ¬S x → ∀ a, S a → adj G x a → 2 ≤ contacts G (without (outside S) x) S) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨x,a,hx,ha,hxa⟩ := contactExists hpos
  have hx' := hh x hx a ha hxa
  obtain ⟨y,b,⟨hy,hyx⟩,hb,hyb⟩ := contactExists (Nat.lt_of_lt_of_le (by decide : 0<2) hx')
  have hy' := hh y hy b hb hyb
  have hap : apart (outside S) S := fun _ h h' => h h'
  by_cases h3 : 0 < contacts G (without (without (outside S) x) y) S
  · obtain ⟨z,p,⟨⟨hz,hzx⟩,hzy⟩,hp,hzp⟩ := contactExists h3
    obtain ⟨u,v,hu,hv,hne,hfx,hfy,hfz⟩ := reserveThree hL x y z
    obtain ⟨R,hR,h₀,hsub⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
    have he : chooseTwo (card S) + 4 ≤ countIn R S + card S := by
      have := monoCount hsub S
      have := discardLoss hr.1 S [(shade c (u,v))];simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil] at *
      omega
    have h₁ : adj R u v := h₀ (u,v) (by simp)
    by_cases hc : col c x a=shade c (u,v)
    · exact twinSpoke hR h2 hN hs he h₁ hu hv hy hz hb hp hfy hfz hzy.symm
        (adjAfterOne hsub hyb (fun h => crossColors hr.1 hy hx hb ha hyx hyb hxa (h.trans hc.symm)))
        (adjAfterOne hsub hzp (fun h => crossColors hr.1 hz hx hp ha hzx hzp hxa (h.trans hc.symm)))
    by_cases hc' : col c y b=shade c (u,v)
    · exact twinSpoke hR h2 hN hs he h₁ hu hv hx hz ha hp hfx hfz hzx.symm (adjAfterOne hsub hxa hc)
        (adjAfterOne hsub hzp (fun h => crossColors hr.1 hz hy hp hb hzy hzp hyb (h.trans hc'.symm)))
    exact twinSpoke hR h2 hN hs he h₁ hu hv hx hy ha hb hfx hfy hyx.symm (adjAfterOne hsub hxa hc) (adjAfterOne hsub hyb hc')
  have hx₂ := contactOrigin hap hy hx hyx hy' (by
    rwa [show without (without (outside S) y) x = without (without (outside S) x) y by
      funext v;apply propext;unfold without;grind])
  have hy₂ := contactOrigin hap hx hy hyx.symm hx' h3
  obtain ⟨u,v,hu,hv,hne,hfx,hfy,_⟩ := reserveThree hL x y y
  obtain ⟨R,hR,h₀,hsub⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
  obtain ⟨a',ha',hx₁⟩ := contactAfterOne hr.1 hsub hx₂
  obtain ⟨b',hb',hy₁⟩ := contactAfterOne hr.1 hsub hy₂
  have h₁ : adj R u v := h₀ (u,v) (by simp)
  exact twinSpoke hR h2 hN hs (by
    have := monoCount hsub S
    have := discardLoss hr.1 S [shade c (u,v)];simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil] at *
    omega) h₁ hu hv hx hy ha' hb' hfx hfy hyx.symm hx₁ hy₁


/-- A low triple avoiding one spoke completes the copy directly.
Otherwise each such deletion leaves only a matching on the low side. -/
theorem smallHighSpokes {d : Nat} (hr : rep c G) (h2 : 2∈J) (hN : card S+1=J.sum)
    (hs : 4 ≤ card S) (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (hL : 5≤card (outside S)) (hpos : 0<contacts G (outside S) S)
    (hl : ∀ x, ¬S x → deg G x ≤ d)
    (he : 2*chooseTwo (card S)+2*d+card (outside S)+2 ≤ 2*UsesColors c) :
    HasRainbowCopy c (3::J) := by
  apply Classical.byContradiction;intro hn
  apply hn
  apply twinSelection hr h2 hN hs hd hL hpos
  intro x hx a ha hxa
  have hno : ¬hasPath G (without (outside S) x) 3 :=
    fun h => hn (lowPathSpoke hr hN hs (by omega) hx ha hxa h)
  have h₁ := egAvoid (by decide : 1≤3) hno
  have h₂ := removeOneCard (X:=outside S) hx
  have h₃ := eraseCount G (outside S) x
  have h₄ := contacts_step G (B:=outside S) (W:=S) (fun _ h h' => h h') hx
  have h₅ := contactsAll G S
  rw [repSize hr] at h₅
  have h₆ := upperDegreeSplit G (S:=S) hx
  have := countCap G S
  have := hl x hx
  omega

end
end MixedForest
