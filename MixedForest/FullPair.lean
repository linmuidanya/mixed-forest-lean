import MixedForest.OppositeCount

/-! # Saturated contacts for one odd and one even order -/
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


theorem NoPairCase.twoOrders (h : NoPairCase c F 1 b 1) :
    ∃ k m, F.Perm [k,m] ∧ k%2=1 ∧ m%2=0 ∧ 5≤k ∧ 4≤m ∧ k/2+m/2=b+2 := by
  have he := h.flag
  unfold soleExtra at he
  have h₄ := h.odds
  have hh := count_components F
  have hl : F.length=2 := by split at he <;> omega
  obtain ⟨k,hk,h₀⟩ := h.mixed.2.1
  have hj := List.perm_cons_erase hk
  have hL := hj.length_eq
  rw [hl,List.length_cons] at hL
  obtain ⟨m,hm⟩ := List.length_eq_one_iff.mp (show (F.erase k).length=1 by omega)
  rw [hm] at hj
  have h₁ := h.sizes k hk
  have h₂ := h.sizes m (hj.mem_iff.mpr (by simp))
  obtain ⟨h₃,h₄',_⟩ := perm_parameters hj
  have := h.budget
  simp only [oddCount,matchingBudget] at h₃ h₄'
  exact ⟨k,m,hj,h₀,by omega,by omega,h₂,by omega⟩

theorem RimCase.fullSecond (h : RimCase c F 1 b η G C x f b w μ E) :
    η=1 ∧ ∃ y, y∉C ∧ x≠y ∧ b≤card (into G (verts C) y) := by
  have hη : η=1 := by
    have := h.flag;unfold soleExtra at this
    have := count_even_pos.mpr h.mixed.2.2
    have := h.cap.1
    split at * <;> omega
  subst η
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction;intro hn
  have he := h.exceptOne (a:=b-1) (by
    intro y hy hh;have : ¬b≤card (into G (verts C) y) := fun h => hn ⟨y,hy,hh,h⟩
    omega)
  have hb := h.many
  have hx := h.chords.2 0 rfl
  rw [show Nat.max (8*(1+2+2*0)) ((1+3+2*0)*(1+3+2*0))=24 by decide] at hx
  have hl := h.firstLine.1
  have h₁ := widthFormula (b:=b) (η:=1) (q:=1) (by omega) (by omega)
  have h₂ := twiceChoose b
  have := congrArg (· * w) (Nat.sub_add_cancel (show 1≤b by omega))
  have := h.account.1
  have hw : w≤4 := by grind
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
  have := Nat.mul_le_mul_left u hw
  have := Nat.zero_le (u*u)
  grind

theorem takeTwoEnds (hp : 2≤P.length) : ∃ Q i j, P=Q++[i,j] := by
  obtain ⟨Q,R,he,hl⟩ := splitAtNumber (P:=P) (k:=P.length-2) (by omega)
  have hh := congrArg List.length he
  rw [List.length_append] at hh
  cases R with
  | nil => simp at hh;omega
  | cons i R =>
    cases R with
    | nil => simp at hh;omega
    | cons j L =>
      have h₀ : L=[] := List.eq_nil_of_length_eq_zero (by simp at hh;omega)
      exact ⟨_,_,_,by rw [he,h₀]⟩

theorem twoBlockCost (hd : Denied A [k,m] (P++i::j::Q))
    (hs : Scattered A (P++i::j::Q)) (hn : (P++i::j::Q).Nodup)
    (hk : 4≤k) (hm : 4≤m) (hl : P.length+2=k) (hr : Q.length+2=m)
    (hb : k/2+m/2≤hits A (P++i::j::Q)+2)
    (ho : k%2+m%2=1) :
    k/2≤hits A P+1+(1-k%2) ∧ m/2≤hits A Q+1+(1-m%2) ∧ 1≤hits A [i,j] := by
  rw [show P++i::j::Q=P++([i,j]++Q) by rfl] at hs hn hd hb
  have h₁ := hd.inside hl hs.pieces.1 (List.nodup_append.mp hn).1 hk
  rw [←List.append_assoc] at hs hn hd
  have ht := hd.next (by rw [List.length_append];simp;omega)
  have h₂ := ht.cap hs.pieces.2 (List.nodup_append.mp hn).2.1
    (by simpa [atLeastFour] using hm) (by simpa using hr)
  have h₃ := hs.pieces.1.pieces.2.half (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  rw [hitsAppend,hitsAppend] at hb
  simp only [evenCount,matchingBudget,List.length_cons,List.length_nil] at h₂ h₃
  omega


theorem splitTwoBlocks (hk : 4≤k) (hm : 4≤m) (hl : P.length+2=m+k) :
    ∃ L i j R, P=L++i::j::R ∧ L.length+2=m ∧ R.length+2=k := by
  obtain ⟨L,Q,rfl,he⟩ := splitAtNumber (P:=P) (k:=m-2) (by omega)
  rw [List.length_append] at hl
  cases Q with
  | nil => simp at hl;omega
  | cons a Q =>
    cases Q with
    | nil => simp at hl;omega
    | cons e Q =>
      simp only [List.length_cons] at hl
      exact ⟨L,a,e,Q,rfl,by omega,by omega⟩

theorem fullFinalOdd (hd : Denied A [m,k] P)
    (hs : Scattered A P) (hn : P.Nodup)
    (hk : 5≤k) (hm : 4≤m) (hl : P.length+2=m+k)
    (hb : k/2+m/2≤hits A P+2)
    (ho : k%2=1) (he : m%2=0) :
    ∃ Q u v, P=Q++[u,v] ∧ A u := by
  obtain ⟨L,i,j,R,rfl,h₁,h₂⟩ := splitTwoBlocks (by omega : 4≤k) hm hl
  have hh := (twoBlockCost hd hs hn hm (by omega) h₁ h₂ (by omega) (by omega)).2.1
  have hr : R≠[] := by intro h;subst R;simp at h₂;omega
  have ht := hd [m] k [] rfl (L++[i,j]) R [] (by simp) (by simp;omega) h₂
  have ha := List.head?_eq_some_head hr
  have hz := List.getLast?_eq_some_getLast hr
  obtain ⟨v,Q,hv,hu⟩ := leadingLast h₂ ho (by omega)
    ((hs.pieces.2.pieces (P:=[i,j]) (Q:=R)).2)
    (List.nodup_append.mp (show ([i,j]++R).Nodup from (List.nodup_append.mp hn).2.1)).2.1
    ha hz (ht _ (.inl ha)) (ht _ (.inr hz)) (by omega)
  exact ⟨L++i::j::Q,v,R.getLast hr,by simpa using congrArg (fun T => L++i::j::T) hv,hu⟩

theorem jointFullImpossible (h : JointTest A B [k,m] P) (hd : Denied A [m,k] P)
    (hk : 5≤k) (hm : 4≤m) (ho : k%2=1) (he : m%2=0)
    (ha : k/2+m/2≤hits A P+2) (hb : k/2+m/2≤hits B P+2) : False := by
  have hl := h.length
  simp at hl
  obtain ⟨L,i,j,R,rfl,h₁,h₂⟩ := splitTwoBlocks (m:=k) (k:=m) hm (by omega) (by omega : P.length+2=k+m)
  have hj := (twoBlockCost h.exactB h.spreadB h.nodup (by omega) hm h₁ h₂ hb (by omega)).2.2
  have hi : ¬B i := by
    intro hi
    have := fromLeft h.exactA h.spreadA h.nodup h₁ ho (by omega) (h.left k (by simp)) hi
    have := (twoBlockCost h.exactA h.spreadA h.nodup (by omega) hm h₁ h₂ ha (by omega)).1
    omega
  have hy : B j := by apply Classical.byContradiction;intro hn;simp [hits,hn,hi] at hj
  obtain ⟨T,u,v,ht,hu⟩ := fullFinalOdd hd h.spreadA h.nodup hk hm (by omega) ha ho he
  obtain ⟨Q,x,y,rfl⟩ := takeTwoEnds (P:=R) (by omega)
  have he' : (L++i::j::Q)++[x,y]=T++[u,v] := by simpa using ht
  have hx : A x := by
    have := List.append_inj_right' he' rfl
    simp at this
    exact this.1.symm ▸ hu
  exact h.right m (by simp) (L++[i]) ((j::Q)++[x]) [y] (by simp)
    (by simp at h₂ ⊢;omega) j x rfl (List.getLast?_concat ..) ⟨hy,hx⟩


theorem RimCase.fullForbidden (h : RimCase c F 1 b η G C x f b w μ E) : False := by
  obtain ⟨rfl,y,hy,hn,hb⟩ := h.fullSecond
  obtain ⟨k,m,hj,hk,hm,ho,he,hk'⟩ := h.toNoPairCase.twoOrders
  have hr : F.Perm [m,k] := hj.trans (List.Perm.swap ..)
  have hx := h.peak.2.1
  have hl := h.space.2.2.1
  have h₀ := noStringOf h.mixed h.avoids
  rw [←hl] at h₀
  obtain ⟨H,P,hH,hP,hc⟩ := openTailClosed h.model h.orbit.best.1 hx hy hn
    (by rw [←h.count];exact h.many) h₀
  have hx' : x∉P := fun h' => hx (hP.perm.mem_iff.mpr h')
  have hy' : y∉P := fun h' => hy (hP.perm.mem_iff.mpr h')
  have hl' : P.length+2=F.sum := by rw [←hP.perm.length_eq,hl]
  have ha {J} (hh : F.Perm J) : ¬Packs H (allV n) J :=
    fun hp => h.avoids ((hp.perm hh.symm).rainbowCopy hH)
  have hd {J} (hh : F.Perm J) : Denied (into G (verts C) x) J P :=
    noAttachment hP.hp (hl'.trans (perm_total hh)) hP.join hx' hy' (ha hh) (fun _ hi => hP.spokes _ hi.2)
  have ht : JointTest (into G (verts C) x) (into G (verts C) y) [k,m] P :=
    ⟨hd hj,noAttachment hP.hp (hl'.trans (perm_total hj)) (adjSym hP.join) hy' hx' (ha hj)
      (fun _ hi => hP.other _ hi.2), hP.scatter h.orbit hx,hP.scatter h.orbit hy,
      hc.2.1,fun _ hi => h.sizes _ (hj.mem_iff.mpr hi),hl'.trans (perm_total hj),
      fun a hh => blockEnds h.model h.avoids hc hl' hx' hy' hn (fun _ hi => hi.2) (fun _ hi => hi.2)
        (J:=[a]) (hj.trans (List.perm_cons_erase hh)) (by simp),
      fun a hh => blockEnds h.model h.avoids hc hl' hy' hx' hn.symm (fun _ hi => hi.2) (fun _ hi => hi.2)
        (J:=[a]) (hj.trans (List.perm_cons_erase hh)) (by simp)⟩
  have h₁ := supportHits (A:=into G (verts C) x) hP.perm (fun _ hi => hi.1)
  have h₂ := supportHits (A:=into G (verts C) y) hP.perm (fun _ hi => hi.1)
  rw [←h.count] at h₁
  exact jointFullImpossible ht (hd hr) ho he hk hm (by omega) (by omega)


theorem RimCase.oneOddSmall (h : RimCase c F 1 b η G C x f p w μ E) :
    p<b ∧ b≤4 := by
  have hp : p<b := by
    have := h.cap.2
    have : p≠b := by intro h';subst p;exact h.fullForbidden
    omega
  refine ⟨hp,?_⟩
  obtain ⟨hq,hb,he,_⟩ := h.toNoPairCase.params
  by_cases ht : 6≤b
  · have hh := wideRim hq hb he (by omega)
    have hh' := h.low (by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.cap.2
    have := smallWeighted hq (by omega) (by omega) (by omega) (h.polynomial ht.symm).1
    omega
  by_cases hj : b=5
  · subst b
    have hD : rimWidth 1 5 η≤56 := by unfold rimWidth;omega
    have hh := h.low hD
    have hp' : p=4 := by omega
    subst p
    have hm := h.atCrossing
    have hx := h.chords.2 1 rfl
    rw [show chooseTwo 4=6 by decide,
      show Nat.max (8*(1+2+2*1)) ((1+3+2*1)*(1+3+2*1))=40 by decide] at hx
    omega
  omega

end
end MixedForest
