import MixedForest.EdgeResidual

/-! # The largest residual cycle closes after a single color ban -/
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

variable {ℓ : Nat}


theorem ownCycle (h : cycleOn G S C) : hasCycle G (verts C) (card (verts C)) :=
  ⟨C,⟨h.1,h.2.1,fun _ h => h,h.2.2.2⟩,(cardList h.2.1).symm⟩

theorem largestCyclePart (hc : cycleOn G S C)
    (h : ¬hasPath G S (C.length+1)) : component G S (verts C) := by
  have hi := hc.2.2.1
  have hl := cardList hc.2.1
  refine ⟨hi,pathVertexConnected (openCycle (allCycle hc)).1,?_⟩
  intro i j hx hy he
  apply Classical.byContradiction;intro hn
  obtain ⟨P,hp,h₁,h₂⟩ := pathOrder (ownCycle hc) hx (l:=C.length) (by have := hc.1;omega)
    (by omega)
  exact h ⟨_,pathPrepend (pathWiden hp hi) h₁ (adjSym he) hy
    (fun h => hn (hp.2.2.1 _ h)),by simp [h₂]⟩

theorem pairArrange (hr : rep c R) (ht : adj R u v) (hp : Packs R (free u v) J)
    (hf : F.Perm (2::J)) : HasRainbowCopy c F :=
  rainbowContain (perm_contained (hf.trans (List.perm_append_singleton _ _).symm))
    (attachAtReserve hr ht hp)

theorem EdgeResidual.shortTriple (h : EdgeResidual c F q b η w R u v)
    (hf : F.Perm (2::3::J)) (hc : cycleOn R (free u v) C)
    (hl : J.sum≤C.length) (hm : 0<J.sum) :
    ¬hasPath R (diffV (free u v) (verts C)) 3 := by
  rintro ⟨P,hp,hP⟩
  have he : Packs R (verts C) J :=
    Packs.fromLong ⟨_,exactSupport (openCycle (allCycle hc)).1,rfl⟩ hm hl
  have hu := Packs.cons hp hP he (fun _ hi => hi.2)
  exact h.avoid (pairArrange h.res.full h.res.pair
    (hu.mono (fun i hi => hi.elim (fun h => h.1) (hc.2.2.1 _))) hf)

theorem tradeTriple (hr : rep c R) (ha : adj R u v)
    (hu : ¬S u) (hv : ¬S v) (hx : ¬S x) (hf : free u v x)
    (he : col c u v≠col c u x) :
    ∃ H, rep c H ∧ Packs H (outside S) [3] ∧
      subgraph (induced (EvenForest.discard c R [col c u x]) S) H := by
  have h₀ := adjNe ha
  have h₁ := hf.1.symm
  obtain ⟨H,hh,hs,hi⟩ := prescribe hr (L:=[(u,v),(u,x)]) (by simp [h₀,h₁])
    (by simp [shade,he])
  have hp := path3 (S:=outside S) hv hu hx (adjSym (hs (u,v) (by simp))) (hs (u,x) (by simp))
    hf.2.symm
  refine ⟨H,hh,Packs.single hp rfl,?_⟩
  rintro e ⟨⟨hR,hc⟩,he⟩
  have h' := offReserved hr ha hu hR he
  exact hi e ⟨hR,by simpa [shade,h'] using hc⟩

theorem traded (hr : rep c R) (ha : adj R u v) (hb : adj R x y)
    (hi : inside S (free u v)) (hx : free u v x) (hy : free u v y) (hz : ¬S x) (ht : ¬S y) :
    ∃ H a, rep c H ∧ Packs H (outside S) [3] ∧
      subgraph (induced (EvenForest.discard c R [a]) S) H := by
  have hu : ¬S u := fun hh => (hi _ hh).1 rfl
  have hv : ¬S v := fun hh => (hi _ hh).2 rfl
  by_cases he : col c u v=col c u x
  · have hn : col c x y≠col c x u := by
      obtain ⟨e,hE,hR⟩ := hb
      have hb' : endsIn (free u v) e := by
        rcases pairVertices hE with h|h <;> unfold endsIn <;> grind
      rw [colSym c x u,←he,←eqCol c hE]
      exact offReserved hr ha (show ¬free u v u from fun hh => hh.1 rfl) hR hb'
    obtain ⟨H,hH,hp,hg⟩ := tradeTriple hr (show adj R x y by exact hb) hz ht hu
      ⟨hx.1.symm,hy.1.symm⟩ hn
    exact ⟨H,_,hH,hp,hg⟩
  obtain ⟨H,hH,hp,hg⟩ := tradeTriple hr ha hu hv hz hx he
  exact ⟨H,_,hH,hp,hg⟩

theorem sevenTrace (hs : card S=7) (he : 16≤countIn R S) : hasPath R S 7 := by
  rw [←hs];apply Classical.byContradiction;intro hx
  obtain ⟨i,_,_,_,_,_,hv⟩ := pathIndex (by omega) hx
  rw [hs] at hv
  have hh : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hh with rfl|rfl|rfl <;> exact (by
    have := Nat.le_trans he hv
    revert this;decide)

theorem someInside (h : 0<countIn G S) : ∃ x y, S x ∧ S y ∧ adj G x y := by
  apply Classical.byContradiction;intro hn
  have hh : noCross G S S := fun i j hi hj he => hn ⟨i,j,hi,hj,he⟩
  have := hh.insideZero;omega

theorem tradeSeven (hr : rep c R) (ha : adj R u v) (hi : inside S (free u v))
    (hs : card S=7) (he : 17≤countIn R S) (hh : 0<countIn R (diffV (free u v) S)) :
    HasRainbowCopy c [2,5,3] := by
  obtain ⟨x,y,hx,hy,hxy⟩ := someInside hh
  obtain ⟨H,a,hH,hp,hg⟩ := traded hr ha hxy hi hx.1 hy.1 hx.2 hy.2
  have hh := discardLoss hr.1 S [a]
  rw [List.length_singleton] at hh
  have ht : countIn (EvenForest.discard c R [a]) S≤countIn H S :=
    monoSize fun e hz => ⟨hg _ hz,hz.2⟩
  have hT : Packs H S [2,5] := Packs.fromLong (sevenTrace hs (by omega)) (by simp) (by simp)
  exact (hT.append hp (fun _ h hh => hh h)).rainbowCopy hH

namespace EdgeResidual
variable (h : EdgeResidual c F q b η w R u v)
include h

theorem topWidth : (b=2 ∧ w≤3) ∨ w+5≤2*b+q := by
  have hp := h.params
  have hh := h.ceiling
  by_cases hb : b=2
  · have := (h.special hb).1
    left;rw [hb,show q=2 by omega] at hh;omega
  right
  by_cases he : q=2
  · subst q
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤b by omega)
    apply Nat.le_of_not_gt;intro hn
    have := Nat.mul_le_mul_left (2*(3+t)) (show 2*(3+t)+2-4≤w by omega)
    rw [show 2*(3+t)+2-4=4+2*t by omega] at this
    grind
  have hl := h.stronger (by omega)
  apply Nat.le_of_not_gt;intro hn
  have ht := Nat.mul_le_mul_left (2*b) (show 2*b+q-4≤w by omega)
  have hu := congrArg (2*b*·) (show (2*b+q-4)+4=2*b+q by omega)
  have hv := Nat.mul_le_mul_left b (show 5≤b by omega)
  have hx := Nat.mul_le_mul (show q≤4 by omega) (show q+1≤5 by omega)
  grind

theorem palette : chooseTwo (2*b+q+1)+2≤UsesColors c ∧
    splitValue n b+2+η≤UsesColors c := by
  have := h.params
  have hx := edgePalette h.pair (by omega) h.budget h.flag h.colors
  rwa [show F.sum-3=2*b+q+1 by omega] at hx

theorem topImpossible (hc : cycleOn R (free u v) C) (hl : C.length=2*b+q+1) : False := by
  have hp := h.params
  have hh : component R (free u v) (verts C) :=
    largestCyclePart hc (by rw [hl];exact h.avoidsPath)
  let X := diffV (free u v) (verts C)
  have he := cardList hc.2.1
  obtain ⟨hE,hM⟩ := componentSplit hh
  change card _ = card _ + card X at hM
  have hw : card X=w := by omega
  have ht := componentExterior h.res (by omega) h.avoid hc hh (fun _ hi => hi)
    (by omega) (by change 0<card X;omega)
  rw [show F.sum-1-C.length=2 by omega,hw] at ht
  have hd := meanPrice h.res.toReserved (T:=X) (diff_in _ _) (diffClosed hh)
    (k:=2) (by unfold X;rw [hw];omega) (by decide)
  have hk := h.palette.1
  apply h.avoid
  apply oneBanFinish h.res.full h.res.pair h.pair (S:=verts C)
    (by omega) (by omega) _ hh.1 (by omega) (by rwa [he,hl])
  rw [he,hl]
  rcases h.topWidth with ⟨h₂,h₃⟩|hu
  · have ha := (h.special h₂).2.trans ((List.Perm.swap 3 5 []).cons 2)
    have hz := egAvoid (by decide : 1≤3) (h.shortTriple ha hc (by simp;omega) (by simp))
    rw [hw] at hz
    have hq : q=2 := by omega
    have hl' : 2*b+q+1=7 := by omega
    rw [hl',show chooseTwo 7=21 by decide] at hk ⊢
    by_cases he' : 0<countIn R (diffV (free u v) (verts C))
    · have ht' := tradeSeven h.res.full h.res.pair hh.1 (by omega) (by omega) he'
      exact (h.avoid (rainbowContain (perm_contained (h.special h₂).2) ht')).elim
    omega
  omega
end EdgeResidual

end
end MixedForest
