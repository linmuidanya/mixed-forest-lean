import MixedForest.ArcPair

/-! # Disjoint missing-pair charges on both sides of an oriented cycle -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


theorem missingEq (G : Graph n) (S : VSet n) :
    missing G S + countIn G S = chooseTwo (card S) := Nat.sub_add_cancel (partCliqueBound G S)

theorem missingGraph (G : Graph n) (S : VSet n) :
    missing G S=countIn (fun e => ¬G e) S := by
  have hh := splitSize (endsIn S) (induced G S) (induced (fun e => ¬G e) S)
    (by intro e;unfold induced;grind) (fun _ h h' => h'.1 h.1)
  rw [cliqueCount] at hh
  unfold missing countIn
  omega

theorem missesContained (G : Graph n) (h : inside A B) : missing G A≤missing G B := by
  rw [missingGraph,missingGraph]
  exact countInside _ h

theorem overlapCap (G : Graph n) (ha : inside A S) (hb : inside B S) :
    countIn G A+countIn G B ≤ countIn G S+chooseTwo (min (card A) (card B)) := by
  let I : VSet n := fun i => A i ∧ B i
  have hl : countIn G I≤chooseTwo (min (card A) (card B)) := by
    apply Nat.le_trans (partCliqueBound G I)
    exact chooseMonotone (Nat.le_min.mpr ⟨cardMono (fun _ hx => hx.1),cardMono (fun _ hx => hx.2)⟩)
  have he := splitSize (induced G B) (induced G I)
    (fun e => induced G B e ∧ ¬endsIn A e)
    (by intro e;simp only [induced,endsIn,I];grind)
    (fun e h h' => h'.2 ⟨h.2.1.1,h.2.2.1⟩)
  have hg := splitSize (induced G S) (induced G A)
    (fun e => induced G S e ∧ ¬endsIn A e)
    (by intro e
        constructor
        · intro h
          exact (Classical.em (endsIn A e)).imp (fun ha => ⟨h.1,ha⟩) (fun h' => ⟨h,h'⟩)
        rintro (h|h)
        · exact ⟨h.1,ha _ h.2.1,ha _ h.2.2⟩
        exact h.1)
    (fun _ h h' => h'.2 h.2)
  have ht : size (fun e => induced G B e ∧ ¬endsIn A e)≤
      size (fun e => induced G S e ∧ ¬endsIn A e) :=
    monoSize (fun _ h => ⟨⟨h.1.1,hb _ h.1.2.1,hb _ h.1.2.2⟩,h.2⟩)
  unfold countIn at hl ⊢
  omega

theorem missOverlap (G : Graph n) (ha : inside A S) (hb : inside B S) :
    missing G A+missing G B ≤ missing G S+chooseTwo (min (card A) (card B)) := by
  rw [missingGraph,missingGraph,missingGraph]
  exact overlapCap _ ha hb

theorem pairAverage (ha : apart A B) (hl : 2≤card A)
    (hp : ∀ i j, A i → A j → i≠j → card (into G B i)+card (into G B j)≤m) :
    contacts G A B≤(m/2)*card A+m%2 := by
  by_cases hh : ∀ i, A i → card (into G B i)≤m/2
  · have := contactsMax ha hh
    omega
  obtain ⟨x,hx,hx'⟩ : ∃ i, A i ∧ m/2<card (into G B i) := Classical.byContradiction
    (fun h => hh (fun i hi => Nat.le_of_not_gt (fun he => h ⟨i,hi,he⟩)))
  have h₁ := removeOneCard hx
  obtain ⟨y,hy⟩ := cardPos (S:=without A x) (by omega)
  have h₂ := hp y x hy.1 hx hy.2
  have hh := contactsMax (G:=G) (A:=without A x) (B:=B)
    (fun _ h => ha _ h.1) (k:=m-card (into G B x)) (fun i hi => by
      have := hp i x hi.1 hx hi.2
      omega)
  rw [contacts_step G ha hx]
  have h₃ : m-card (into G B x)≤m/2 := by omega
  have h₄ := Nat.mul_le_mul_right (card (without A x)-1) h₃
  have he := congrArg ((m-card (into G B x))*·)
    (show card (without A x)=card (without A x)-1+1 by omega)
  have hf := congrArg (m/2*·) (show card A=card (without A x)-1+2 by omega)
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_add,Nat.mul_two] at hf
  omega

structure EndsCharge (G : Graph n) (S A I J : VSet n) (p : Nat) : Prop where
  inA : inside A S
  inI : inside I S
  inJ : inside J S
  leftGap : apart A I
  rightGap : apart A J
  marks : card A=p
  left : card I=p
  right : card J=p
  clean : noCross G I I
  other : noCross G J J
  pair : ∀ i j, I i → I j → i≠j → card (into G S i)+card (into G S j)≤card S
  regular : ∀ i, I i → J i → card (into G S i)≤p


theorem Orbit.charge (h : Orbit G S C f) (hp : Peak G S C x) (hl : 4≤C.length)
    (ha : A=into G (verts C) x) (hi : B=forward f A) :
    ∃ g J, J=forward g A ∧ (∀ i∈C, f (g i)=i) ∧ (∀ i∈C, g (f i)=i) ∧
      EndsCharge G (verts C) A B J (card A) := by
  subst B A
  let A := into G (verts C) x
  have hA : inside A (verts C) := fun _ hz => hz.1
  obtain ⟨P,g,hg,he,h₁,h₂⟩ := h.back
  have hev := permSupport he
  have hw : inside A (verts P) := by rw [←hev];exact hA
  have hxo : x∉P := fun h => hp.2.1 (he.mem_iff.mpr h)
  have hj := hg.noSuccessor hp.1 hxo
  rw [←hev] at hj
  refine ⟨g,forward g A,rfl,h₂,h₁,hA,h.arcIn hA,?_,?_,?_,rfl,h.arcSize hA,
    hg.arcSize hw,h.noSuccessor hp.1 hp.2.1,hj,?_,?_⟩
  · rw [hev]
    exact hg.arcIn hw
  · rintro _ hi ⟨j,hj,rfl⟩
    exact h.banNext hl hp.1 hp.2.1 hj hi.2
  · rintro _ hi ⟨j,hj,rfl⟩
    exact hg.banNext (by rw [←he.length_eq];exact hl) hp.1 hxo (a:=j)
      (by rw [←hev];exact hj) hi.2
  · intro i j hi hj hn
    rw [cardList h.best.1.2.1]
    exact h.pairSum hp.1 hp.2.1 hi hj hn
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,heq⟩
  apply h.regularPrice hp hi
  rw [←heq,h₂ _ hj.1]
  exact hj.2

end
end MixedForest
