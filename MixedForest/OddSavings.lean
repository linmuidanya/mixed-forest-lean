import MixedForest.QuadBounds

/-! # Odd circumference and the two-contact endpoint -/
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


theorem EndsCharge.parity {I : VSet n} (h : EndsCharge G S A I B p)
    (hw : card (diffV I B)=w) (hc : card S=2*k+1) (hu : w≠1)
    (hp : 2*p≤k) : p*k≤missing G S+1 := by
  have hz : contacts G (diffV I B) (diffV S I)≤k*w+1 := by
    by_cases hl : 2≤w
    · have hh := pairAverage (G:=G) (A:=diffV I B) (B:=diffV S I)
        (fun _ hi hm => hm.2 hi.1) (by omega) (m:=card S) (by
          intro i j hi hj he
          have ha (z) : card (into G (diffV S I) z)≤card (into G S z) :=
            cardMono (fun _ hx => ⟨hx.1.1,hx.2⟩)
          exact Nat.le_trans (Nat.add_le_add (ha i) (ha j)) (h.pair _ _ hi.1 hj.1 he))
      rw [hw,hc,show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at hh
      exact hh
    have hh := contactsMax (G:=G) (A:=diffV I B) (B:=diffV S I)
      (fun _ hi hm => hm.2 hi.1) (k:=n) (fun _ _ => cardLe _)
    rw [hw,show w=0 by omega,Nat.mul_zero] at hh; omega
  have ht : inside (diffV I B) I := fun _ hx => hx.1
  have hv := contactsMax (G:=G) (A:=diffV I (diffV I B)) (B:=diffV S I)
    (fun _ hi hr => hr.2 hi.1) (k:=p) (fun i hi => by
      have hx : B i := Classical.byContradiction fun h' => hi.2 ⟨hi.1,h'⟩
      exact Nat.le_trans (cardMono (fun _ hv => ⟨hv.1.1,hv.2⟩)) (h.regular i hi.1 hx))
  have he := cardSubtract ht
  rw [hw,h.left] at he
  have h₀ := congrArg (p*·) he
  have ha := contacts_split G ht (cutApart S I)
  have h₁ := splitRect G h.inI
  rw [h.clean.insideZero] at h₁
  have h₂ := h.remaining hw
  have h₃ := missingEq G S
  have h₄ := missingEq G (diffV S I)
  have h₅ := twiceChoose (card S)
  have h₆ := twiceChoose (card (diffV S I))
  have h₇ := twiceChoose w
  have h₈ := cardSubtract h.inI
  rw [h.left] at h₈
  have hw' := h.room hw
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hw'.1
  have h₉ := Nat.mul_le_mul_right u (show w+3*p≤2*k+1 by omega)
  have h₁₀ := congrArg (· * (w+3*p)) hu
  have h₁₁ := congrArg (· * (2*k+1)) hu
  have h₁₂ := congrArg (fun x => x*x) h₈
  have h₁₃ := congrArg (p*·) h₈
  have h₁₄ := congrArg (p*·) hc
  grind


theorem EndsCharge.seven {I : VSet n} (h : EndsCharge G S A I B p)
    (hc : card S=37) (hp : 2≤p) (hp' : p≤9) (he : missing G S+2≤18*p) :
    p=2 ∧ missing G S=34 ∧ ∃ i, I i ∧ B i := by
  have hw : card (diffV I B)=1 := by
    apply Classical.byContradiction;intro h'
    have := h.parity rfl (k:=18) hc h' (by omega)
    omega
  have ha := h.orientedCost hw (κ:=37-2*p) (by omega)
  rw [show chooseTwo 1=0 by decide,show gapLoss (37-2*p) 1=2*(37-2*p) by simp [gapLoss]] at ha
  have hh : p=2 := by
    apply Classical.byContradiction;intro hn
    have hh := twiceChoose p
    have hg := congrArg (p*·) (Nat.sub_add_cancel (show 2*p≤37 by omega))
    have h₀ : p*p+27≤12*p := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤p by omega)
      have := Nat.mul_le_mul_left v (show v≤6 by omega)
      grind
    grind
  subst p
  rw [show chooseTwo 2=1 by decide] at ha
  refine ⟨rfl,by omega,?_⟩
  apply Classical.byContradiction;intro hn
  have hu : inside I (diffV I B) := fun i hi => ⟨hi,fun hj => hn ⟨_,hi,hj⟩⟩
  have := h.left; have := cardMono hu;omega

theorem RimCase.lowCenter (h : RimCase c F 7 14 η G C x f p w μ E)
    (hp : p≤9) :
    p=2 ∧ μ=34 ∧ ∃ i, into G (verts C) x i ∧ adj G x (f (f i)) ∧
      card (into G (verts C) (f i))≤2 := by
  have hη : η=1 := by have := h.toNoPairCase.params;omega
  subst η
  have hW := h.firstLine
  rw [show rimWidth 7 14 1=504 by decide] at hW
  have he := Nat.le_trans h.account.1 (Nat.le_trans h.max
    (Nat.mul_le_mul_left p (show w≤18 by omega)))
  have hl := h.length
  obtain ⟨g,J,hj,hg,_,hc⟩ := h.orbit.charge h.peak (by omega)
    (A:=into G (verts C) x) rfl rfl
  rw [←h.count] at hc
  rw [h.loss] at he ⊢
  obtain ⟨ht,hu,i,hi,hI⟩ := hc.seven h.space.2.2.2 h.many hp
    (by rw [Nat.mul_comm] at he;exact he)
  have hy := hc.regular i hi hI
  rw [hj] at hI
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨j,hj,heq⟩ := hI
  have ht' := hg j hj.1
  rw [heq] at ht'
  exact ⟨ht,hu,a,ha,by rw [ht'];exact hj.2,by omega⟩

theorem twoSmallInside (hu : S u) (hv : S v) (hne : u≠v)
    (hd : card (into G S u)≤k) (he : card (into G S v)≤k) :
    countIn G S≤chooseTwo (card S-2)+2*k := by
  let A := verts [u,v]
  have hA : inside A S := by
    intro z hz; simp [A,verts] at hz;grind
  have hc : card A=2 := cardList (p:=[u,v]) (by simp [hne])
  have hs := lowCharge (G:=G) (k:=k) hA (by
    intro z hz;rw [←intoEq G (hA _ hz)]
    simp [A,verts] at hz;grind)
  have hn := cardSubtract hA
  have hh := partCliqueBound G (diffV S A)
  rw [show card S-2=card (diffV S A) by omega,Nat.mul_comm 2 k]
  rw [hc] at hs;omega


theorem saturatedAt (ha : apart A B)
    (hp : ∀ i, A i → card (into G B i)≤p) (he : p*card A≤contacts G A B)
    (hx : A x) : card (into G B x)=p := by
  have hm := contactsMax (G:=G) (A:=without A x) (B:=B) (fun v h => ha v h.1)
    (fun v h => hp v h.1)
  rw [←removeOneCard hx,Nat.mul_add,Nat.mul_one,contacts_step G ha hx] at he
  have := hp x hx
  omega

theorem RimCase.sevenLow (h : RimCase c F 7 14 η G C x f p w μ E)
    (hp : p≤9) (hf : Unusable F 2) : False := by
  have hη : η=1 := by have := h.toNoPairCase.params;omega
  subst η
  have hW := h.firstLine
  rw [show rimWidth 7 14 1=504 by decide] at hW
  obtain ⟨rfl,rfl,i,hi,_,hd⟩ := h.lowCenter hp
  obtain ⟨y,hy,hne⟩ := h.second
  have hl := h.account.1
  have hs : card (into G (verts C) y)=2 := by
    apply saturatedAt (fun _ h h' => h h') (A:=outside (verts C))
      (fun z hz => Nat.le_trans (h.peak.2.2 C h.orbit.best z trivial hz) (Nat.le_of_eq h.count.symm)) _ hy
    rw [←h.width,←h.total];omega
  have h' : RimCase c F 7 14 1 G C y f 2 w 34 E := { h with
    peak := ⟨trivial,hy,by rw [hs, h.count]; exact h.peak.2.2⟩
    count := hs.symm }
  obtain ⟨_,_,j,hj,hu,he⟩ := h'.lowCenter hp
  have hn : i≠j := by
    intro hh;subst j
    have hL := h.length
    exact h.orbit.blocks (fun h' => h.avoids (h'.rainbowCopy h.model))
      h.space.2.2.1 (by decide) (by omega) hf h.peak.2.1 hy hne hi hu
  have hm := twoSmallInside (S:=verts C) (h.orbit.step hi.1) (h.orbit.step hj.1)
    (fun heq => hn (h.orbit.inject hi.1 hj.1 heq)) hd he
  have hc := missingEq G (verts C)
  rw [←h.loss,h.space.2.2.2,show chooseTwo 37=666 by decide] at hc
  rw [h.space.2.2.2,show chooseTwo (37-2)=595 by decide] at hm
  omega

end
end MixedForest
