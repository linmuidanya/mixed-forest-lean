import MixedForest.PartWindow

/-! # The path through a block and a branch -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


theorem joinedPath (hp : pathOn G A P) (hq : pathOn G B Q)
    (hx : P.getLast?=some x) (hy : Q.head?=some y) (he : adj G x y)
    (hd : apart A B) (ha : inside A S) (hb : inside B S) : pathOn G S (P++Q) := by
  refine ⟨by simp [hp.1],List.nodup_append.mpr ⟨hp.2.1,hq.2.1,?_⟩,?_,
    linkJoin hp.2.2.2 hq.2.2.2 hx hy he⟩
  · rintro i hi j hj rfl
    exact hd _ (hp.2.2.1 _ hi) (hq.2.2.1 _ hj)
  intro i hi
  exact (List.mem_append.mp hi).elim (fun h => ha _ (hp.2.2.1 _ h)) (fun h =>
    hb _ (hq.2.2.1 _ h))

theorem rootedLength (hc : connected G A) (hx : A x) (hQ : cycleOn G A Q) :
    ∃ P, pathOn G A P ∧ P.head?=some x ∧ Q.length≤P.length := by
  have := hQ.1
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l:=Q) (by omega)
  obtain ⟨B,hb,hh,hl⟩ := hc.2 _ _ hx (hQ.2.2.1 _ hy)
  obtain ⟨R,hr,hR,hs,hi⟩ := pathToCycle (cycleWiden hQ (fun _ _ => trivial)) hy B hb hl
  exact ⟨R,⟨hr.1,hr.2.1,fun x hx => (hi x hx).elim (hQ.2.2.1 _) (hb.2.2.1 _),hr.2.2.2⟩,
    hR.trans hh,hs⟩

theorem meetRoot (hp : pathOn G B P) (h₁ : P.head?=some v)
    (hq : pathOn G (plusRoot A v) Q) (h₂ : Q.head?=some v)
    (ha : inside A S) (hb : inside B S) (hdis : apart B A) :
    hasPath G S (P.length+Q.length-1) := by
  cases Q with
  | nil => simp at h₂
  | cons a Q =>
    simp at h₂
    subst a
    cases Q with
    | nil => exact ⟨_,pathWiden hp hb,by simp⟩
    | cons y Q =>
      have ⟨he,ht⟩ := headAdj hq
      have hw : pathOn G A (y::Q) :=
        ⟨ht.1,ht.2.1,fun i hi => (ht.2.2.1 _ hi).resolve_left
          (fun e => (List.nodup_cons.mp hq.2.1).1 (e ▸ hi)),ht.2.2.2⟩
      exact ⟨_,joinedPath (pathReverse hp) hw (List.getLast?_reverse.trans h₁) rfl he hdis hb ha,
        by simp⟩

theorem addConnected (hc : connected G A) (hx : A x) (he : adj G v x) :
    connected G (plusRoot A v) := by
  apply connectedExtension hc (fun _ h => Or.inr h)
  rintro T ht hcl y (rfl|hy)
  · exact hcl x _ (ht x hx) (.inl rfl) (adjSym he)
  exact ht y hy

theorem blockPoint (hb : block G (allV n) B) (hc : connected G S) (hi : inside B S)
    (ht : component G (diffV S B) T) :
    ∃ v, B v ∧ (∃ y, T y ∧ adj G v y) ∧
      ∀ x y, B x → T y → adj G x y → x = v := by
  have hex : ∃ v, B v ∧ ∃ y, T y ∧ adj G v y := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hj⟩ := ht.2.1.1
    obtain ⟨x,hx⟩ := hb.2.1.2.1.1
    have hu := propagate hc (ht.1 i hj).1 hj (fun i j h' _ hs ha =>
      ht.2.2 _ _ h' ⟨hs,fun hj => h ⟨j,hj,i,h',adjSym ha⟩⟩ ha)
    exact (ht.1 x (hu x (hi x hx))).2 hx
  obtain ⟨v,hv,y,hy,ha⟩ := hex
  refine ⟨v,hv,⟨y,hy,ha⟩,?_⟩
  intro w z hw hz ha'
  apply Classical.byContradiction
  intro hn
  obtain ⟨Q,hq,hh,hl⟩ := ht.2.1.2 _ _ hy hz
  have hu := blockEar hb.2.1 hv hw (Ne.symm hn) ha ha'
    (pathWiden hq (T := allV n) (fun _ _ => trivial)) hh hl
    (fun i h => (ht.1 _ (hq.2.2.1 i h)).2)
  exact (ht.1 y hy).2 (hb.2.2 _ (fun _ h => Or.inl h) (fun _ _ => trivial) hu y
    (Or.inr (List.mem_of_head? hh)))

theorem countRoot (hdis : apart B A) (hv : B v)
    (hu : ∀ x y, B x → A y → adj G x y → x=v) :
    countIn G (plusRoot A v)=countIn G A+contacts G B A := by
  have ho : noCross G (without B v) A := fun x y hx hy ha =>
    hx.2 (hu _ _ hx.1 hy ha)
  rw [contacts_step G hdis hv,ho.zero,Nat.zero_add,eraseCount G _ v,rootDrop (hdis _ hv)]
  suffices degreeIn G (plusRoot A v) v=card (into G A v) from by rw [this]
  apply congrArg card
  funext y
  apply propext
  simp only [neighbors,indAdj,plusRoot,into]
  exact ⟨fun h => ⟨h.2.2.resolve_left (Ne.symm (adjNe h.1)),h.1⟩,
    fun h => ⟨h.2,.inl trivial,.inr h.1⟩⟩

theorem sumOutside {T : VSet n} (hd : apart B T)
    (h : ∀ A, component G T A →
      2*(countIn G A+contacts G B A)≤k*card A) :
    2*(countIn G T+contacts G B T)≤k*card T := by
  by_cases hz : ∃ x, T x
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨A,ha,hm⟩ := componentAt G hz
    have hh := h A ha
    have hl : card (diffV T A)<card T :=
      cardStrict (fun _ h => h.1) hz (fun hv => hv.2 hm)
    have hi : apart B (diffV T A) := fun i x h => hd _ x h.1
    have hr : ∀ U, component G (diffV T A) U →
        2*(countIn G U+contacts G B U)≤k*card U := by
      intro U hu
      apply h
      refine ⟨fun _ hv => (hu.1 _ hv).1,hu.2.1,?_⟩
      intro x y hx hy he
      exact hu.2.2 x y hx ⟨hy,fun hv =>
        (hu.1 _ hx).2 (ha.2.2 y x hv (hu.1 _ hx).1 (adjSym he))⟩ he
    have hc := sumOutside hi hr
    obtain ⟨he,hc'⟩ := componentSplit ha
    rw [he,contacts_comm,contacts_split G ha.1 (fun _ hx hy => hd _ hy hx),
      contacts_comm G A B,contacts_comm G (diffV T A) B,hc',Nat.mul_add k]
    omega
  have h₀ : noCross G B T := fun _ y _ hy _ => hz ⟨y,hy⟩
  have h₁ : noCross G T T := fun _ y _ hy _ => hz ⟨y,hy⟩
  rw [h₀.zero,h₁.insideZero];omega
termination_by card T

theorem blockCharge (hB : cycleBlock G C B) (hs : connected G S)
    (hi : inside B S) (hp : ¬hasPath G S N) (hN : 0<N)
    (hk : 2≤k) (hgap : N≤C.length+k) :
    2*countIn G S≤2*countIn G B+k*(card S-card B) := by
  have hc : ∀ A, component G (diffV S B) A →
      2*(countIn G A+contacts G B A)≤k*card A := by
    intro A ha
    obtain ⟨v,hv,⟨y,hy,he⟩,hu⟩ := blockPoint hB.2.1 hs hi ha
    have hdis : apart B A := fun _ hb hx => (ha.1 _ hx).2 hb
    have hc := addConnected ha.2.1 hy he
    have hh : ∀ Q, cycleOn G (plusRoot A v) Q → Q.length≤k := by
      intro Q hq
      obtain ⟨R,hr,h₁,hl⟩ := rootedLength hc (.inl rfl) hq
      obtain ⟨P,hp',h₂,hl'⟩ := rootCyclePath hB hv
      obtain ⟨U,hU,heq⟩ := meetRoot hp' h₂ hr h₁ (fun i h => (ha.1 i h).1) hi hdis
      exact Nat.le_of_not_gt (fun hh => hp (pathLengthDown hU hN (by omega)))
    have h := egCycleBound hk (by rw [rootedCard (hdis _ hv)];omega) hh
    rw [rootedCard (hdis _ hv),countRoot hdis hv hu,Nat.mul_add k,Nat.mul_one] at h
    omega
  have h := sumOutside (cutApart S B) hc
  rw [splitRect G hi,show card S-card B=card (diffV S B) by have := cardSubtract hi;omega]
  omega

end
end MixedForest
