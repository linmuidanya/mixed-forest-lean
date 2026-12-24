import MixedForest.PairWindow

/-! # Two exterior insertions in a complete block -/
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

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}


theorem fillCliqueCycle (hc : clique G S) (hp : pathOn G (allV n) P)
    (hx : ¬S x) (hy : ¬S y) (hne : x≠y) (hu : x∈P) (hv : y∈P)
    (hi : S i) (hj : S j) (h₀ : i≠j) (hh : P.head?=some i) (he : P.getLast?=some j)
    (hl : 3≤P.length) (hk : P.length+k≤card S+2) :
    ∃ Q, cycleOn G (allV n) Q ∧ Q.length=P.length+k := by
  induction k generalizing P i with
  | zero =>
    exact ⟨P,kpClose hp hh he (stableCliqueAdj hc hj hi (Ne.symm h₀)) hl,rfl⟩
  | succ k ih =>
    have hs : card (plusRoot (plusRoot S x) y)=card S+2 := by
      rw [rootedCard (by exact fun h => h.elim (Ne.symm hne) hy : ¬plusRoot S x y),
        rootedCard hx]
    have hv' := cardList hp.2.1
    obtain ⟨z,hz,hz'⟩ := cardPos (show 0<card (diffV (plusRoot (plusRoot S x) y) (verts P)) by
      have := cardAfter (plusRoot (plusRoot S x) y) (verts P)
      omega)
    have hzS : S z := (hz.resolve_left (fun h => hz' (h ▸ hv : z∈P))).resolve_left
      (fun h => hz' (h ▸ hu : z∈P))
    have hzi : z≠i := by rintro rfl;exact hz' (List.mem_of_head? hh)
    have hzj : z≠j := by rintro rfl;exact hz' (List.mem_of_getLast? he)
    have hp' := pathPrepend hp hh (stableCliqueAdj hc hzS hi hzi) trivial hz'
    have hj' : (z::P).getLast?=some j := by
      cases P with
      | nil => simp at hh
      | cons a t => exact he
    obtain ⟨L,hl',hk'⟩ := ih hp' (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)
      hzS hzj rfl hj' (by simp;omega) (by simp;omega)
    exact ⟨L,hl',by rw [hk',List.length_cons];omega⟩

theorem twoCliqueInserts (hc : clique G S) (hx : ¬S x) (hy : ¬S y) (hne : x≠y)
    (hi : S i) (hj : S j) (hu : S u) (hv : S v)
    (ha : adj G x i) (hb : adj G x j) (hd : adj G y u) (he : adj G y v)
    (hij : i≠j) (hiu : i≠u) (hiv : i≠v) (hjv : j≠v) (huv : u≠v)
    (hs : 5≤card S) : ∃ Q, cycleOn G (allV n) Q ∧ Q.length=7 := by
  have hxy (i) (h : S i) : i≠x ∧ i≠y ∧ x≠i ∧ y≠i := by grind
  have := hxy i hi;have := hxy j hj;have := hxy u hu;have := hxy v hv
  by_cases h : j=u
  · subst u
    have hp := path4 (S:=allV n) trivial trivial trivial trivial hb (adjSym hd) he hne
      (by grind) hjv
    have hp' := pathPrepend hp rfl (adjSym ha) trivial (by simp;grind)
    exact fillCliqueCycle (k:=2) hc hp' hx hy hne (by simp) (by simp) hi hv hiv rfl rfl
      (by simp) (by simp;omega)
  have hp := path4 (S:=allV n) trivial trivial trivial trivial
    (stableCliqueAdj hc hj hu h) (adjSym hd) he (by grind) hjv huv
  have hp' := pathPrepend hp rfl hb trivial (by simp;grind)
  have hp'' := pathPrepend hp' rfl (adjSym ha) trivial (by simp;grind)
  exact fillCliqueCycle (k:=1) hc hp'' hx hy hne (by simp) (by simp) hi hv hiv rfl rfl
    (by simp) (by simp;omega)

theorem cliqueRowsEqual (hc : clique G S) (hs : 5≤card S)
    (hx : ¬S x) (hy : ¬S y) (ha : 2≤card (into G S x))
    (hb : 2≤card (into G S y))
    (hl : ∀ Q, cycleOn G (allV n) Q → Q.length<7) : inside (into G S y) (into G S x) := by
  intro v hv
  apply Classical.byContradiction;intro hh
  have hne : x≠y := by rintro rfl;exact hh hv
  obtain ⟨u,hu,huv⟩ := cardPos (show 0<card (without (into G S y) v) by
    have := removeOneCard hv;omega)
  obtain ⟨i,j,hi,hj,hij⟩ := twoVerts ha
  have hi' : i≠v := by rintro rfl;exact hh hi
  have hj' : j≠v := by rintro rfl;exact hh hj
  have ht (a b) (ha : into G S x a) (hb : into G S x b)
      (h : a≠b) (ha' : a≠v) (hb' : b≠v) (hg : a≠u) : False := by
    obtain ⟨Q,hQ,hL⟩ := twoCliqueInserts hc hx hy hne ha.1 hb.1 hu.1 hv.1 ha.2 hb.2 hu.2 hv.2
      h hg ha' hb' huv hs
    have := hl Q hQ;omega
  by_cases he : i=u
  · exact ht j i hj hi hij.symm hj' hi' (by grind)
  exact ht i j hi hj hij hi' hj' he


namespace ThirdCase
variable (d₄ : FourGap G C P x f g A I B T U b)
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h d₄

theorem smallestGap (hb : b=2) : False := by
  have hs := h.space
  have hp := h.toNoPairCase.params
  have hw := h.tightLoss rfl
  have ha := d₄.charge
  have h₁ := sizeIntersect I B
  rw [←d₄.rim,d₄.sizes.2.2.2.2.1,ha.left,ha.right] at h₁
  obtain ⟨j,hj,hj'⟩ := cardPos (show 0<card (fun i => I i ∧ B i) by omega)
  have hj₀ := ha.inI _ hj
  let L := without (verts C) j
  have hL : card L=5 := by
    have := removeOneCard hj₀
    unfold L;omega
  have h₀ : 12≤countIn G (verts C) := by
    have hi := missingEq G (verts C)
    rw [←h.loss, show card (verts C)=6 by omega,show chooseTwo 6=15 by decide] at hi
    rw [hb,show chooseTwo 2=1 by decide] at hw;omega
  have hm : clique G L ∧ 2≤card (into G (verts C) j) := by
    rw [eraseCount G _ j,←intoEq G hj₀] at h₀
    have hh : countIn G L≤10 := by
      have hh := partCliqueBound G L
      rwa [hL,show chooseTwo 5=10 by decide] at hh
    have := ha.regular j hj hj'
    change 12≤countIn G L+_ at h₀
    exact ⟨cliqueOfEdges (by rw [hL,show chooseTwo 5=10 by decide];omega),by omega⟩
  have hu : inside A L := fun i hi => ⟨ha.inA _ hi,fun h => ha.leftGap _ hi (h ▸ hj)⟩
  have ht : into G L x=A := by
    apply insideEq
    · rw [d₄.marks];exact fun _ hi => ⟨hi.1.1,hi.2⟩
    apply cardMono;intro i hi
    exact ⟨hu i hi,((d₄.marks ▸ hi) : into G (verts C) x i).2⟩
  have hQ (y) (hy : ¬L y) : 2≤card (into G L y) := by
    by_cases he : y=j
    · subst y
      apply Nat.le_trans hm.2
      exact cardMono (fun i hi => ⟨⟨hi.1,(adjNe hi.2).symm⟩,hi.2⟩)
    have h' : y∉C := fun hi => hy ⟨hi,he⟩
    have hl := h.allCross d₄ h'
    have hv : 2≤card (into G (verts C) y) := by omega
    apply Nat.le_trans hv
    apply cardMono;intro i hi
    refine ⟨⟨hi.1,?_⟩,hi.2⟩
    rintro rfl
    exact d₄.noMiddle h' rfl hv hi hj hj'
  have hn : ¬L x := fun hh => h.peak.2.1 hh.1
  have hf (y) (hy : outside A y) : card A≤card (into G A y) := by
    by_cases he : L y
    · apply cardMono
      exact fun i hi => ⟨hi,stableCliqueAdj hm.1 he (hu _ hi) (by rintro rfl;contradiction)⟩
    have hb' := cliqueRowsEqual hm.1 (by omega) hn he (hQ x hn) (hQ y he)
      (by intro Q hQ;have := h.best.2 Q hQ;omega)
    rw [ht] at hb'
    apply Nat.le_trans (show card A≤card (into G L y) by rw [ha.marks];have := hQ y he;omega)
    exact cardMono fun i hi => ⟨hb' i hi,hi.2⟩
  have hh := contactsMin (G:=G) (show apart (outside A) A from fun _ h => h) hf
  apply h.toNoPairCase.thin h.repr.2.1 ha.marks _ (by omega) (by omega)
  rw [holesFlip];unfold holes;rw [Nat.mul_comm]
  omega
end ThirdCase

theorem ThirdCase.oneImpossible (h : ThirdCase c F 1 b η 𝒯 G C x f p w μ) : False := by
  have hp := h.exactContacts;subst p
  have hs := h.space
  have hh := h.toNoPairCase.params
  obtain ⟨P,g,hg,hc,hfg,hgf,ha⟩ := h.flanks rfl
  have hb := gapPresent h.orbit ha.inA rfl rfl hfg (by rw [ha.marks];omega)
    (by rw [ha.marks];omega)
  have ht := ha.room rfl
  let I := forward f (into G (verts C) x)
  let B := forward g (into G (verts C) x)
  by_cases hw : card (diffV I B)=2
  · exact h.twoShort hg hc rfl ha rfl rfl hw
  let U := unionV I B
  have hd : FourGap G C P x f g (into G (verts C) x) I B (diffV (verts C) U) U b :=
    ⟨h.orbit,hg,hc,hfg,hgf,h.peak.2.1,by omega,by omega,rfl,rfl,rfl,ha,
      by unfold I B at *;omega,rfl,rfl⟩
  by_cases he : b=2
  · exact h.smallestGap hd he
  exact h.largerGap hd (by omega)

end
end MixedForest
