import MixedForest.TurnPrice

/-! # A weighted loss on the alternating cycle -/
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


theorem independentCost (hi : inside A S) (hc : noCross G A A) (hs : card S=2*p)
    (ha : card A=p) (hu : inside U A)
    (hd : ∀ v, U v → card (into G S v)≤d) (ht : d+t=p) :
    chooseTwo p+t*card U≤missing G S := by
  have hsplit := splitRect G hi
  rw [hc.insideZero,contacts_split G hu (cutApart S A)] at hsplit
  have h₁ := contactsMax (G:=G) (k:=d) (B:=diffV S A) (A:=U)
    (fun i hi => cutApart S A i (hu _ hi)) (by
      intro i hi; apply Nat.le_trans _ (hd i hi)
      exact cardMono (fun _ hj => ⟨hj.1.1,hj.2⟩))
  have h₂ := cardSubtract hi
  have h₃ := cardSubtract hu
  have hv : card (diffV S A)=p := by omega
  have h₄ := contactsMax (G:=G) (k:=p) (B:=diffV S A) (A:=diffV A U)
    (fun i hi => cutApart S A i hi.1)
    (fun _ _ => Nat.le_trans (cardMono (fun _ h => h.1)) (Nat.le_of_eq hv))
  have h₅ := partCliqueBound G (diffV S A)
  rw [hv] at h₅
  have h₆ := missingEq G S
  rw [hs] at h₆
  have := twiceChoose p
  have := twiceChoose (2*p)
  rw [ha] at h₃
  have := congrArg (p * ·) h₃
  have := congrArg (· * card U) ht
  grind

theorem ThirdCase.flankCost (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
    (hc : C.length=2*p) (hy : y∉C) (hne : x≠y)
    (hr : card (into G (verts C) y)=r) (ht : r+t=p) :
    chooseTwo p+t*(r-t)≤μ := by
  have hl : 4≤C.length := by have := h.space;have := h.toNoPairCase.params;omega
  obtain ⟨_,_,_,_,_,ha⟩ := h.charge
  have hh : card (verts C)=2*p := (cardList h.best.1.2.1).trans hc
  by_cases hh' : r≤t
  · rw [Nat.sub_eq_zero_of_le hh',Nat.mul_zero,h.loss]
    simpa using independentCost ha.inI ha.clean hh ha.left (U:=fun _ => False)
      (d:=p) (t:=0) (fun _ h => h.elim) (fun _ h => h.elim) (by simp)
  have h₀ : C.length=2*card (into G (verts C) x) := by rw [←h.count,hc]
  have h₁ := h.orbit.smallOffMark trivial h.peak.2.1 hl h₀ trivial hy (by omega)
  obtain ⟨U,hU,hu,hd⟩ := h.orbit.tiedFlanks h.peak h.least hy hne hl rfl rfl h₁ h₀
  rw [hr,←h.count] at hu
  rw [h.loss]
  have hg := independentCost ha.inI ha.clean hh ha.left hU hd (t:=t) (by omega)
  have := Nat.mul_le_mul_left t (show r-t≤card U by omega)
  omega

theorem ThirdCase.otherPrices (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
    (hc : C.length=2*p) (hp : 0<p) (hr : 1≤r)
    (hd : ∀ y, y∉C → x≠y → card (into G (verts C) y)≤r) :
    2*(UsesColors c+μ) + (2*r+1)≤2*chooseTwo C.length+2*p+(2*r+1)*w := by
  let A := active G (verts C)
  have hl : 4≤C.length := by have := h.space;have := h.toNoPairCase.params;omega
  have hx : A x := by
    obtain ⟨i,hi,he⟩ := cardPos (show 0<card (into G (verts C) x) by rwa [←h.count])
    exact ⟨h.peak.2.1,i,hi,he⟩
  have hz : degreeIn G A x=0 := by
    rw [←intoEq G hx]
    apply Nat.eq_zero_of_not_pos;intro hf
    obtain ⟨i,hi,he⟩ := cardPos hf
    exact h.orbit.noPartner trivial hx.1 hl (by rwa [←h.count]) trivial hi.1 hi.2 he
  have hg := (h.toShortWindow.shallow h.length).matching
  have ha : apart A (verts C) := fun _ hi => hi.1
  have hm := matchPrice (A:=without A x) (B:=verts C) (k:=2*r+1)
    (fun _ _ _ hi hj hz => hg _ _ _ hi.1 hj.1 hz.1)
    (fun _ hi => hi.1.1)
    (by intro i hi;have := hd i hi.1.1 hi.2.symm;omega)
    (by intro i j hi hj _;have := hd i hi.1.1 hi.2.symm;have := hd j hj.1.1 hj.2.symm;omega)
  have hu := h.toShortWindow.account h.length
  change UsesColors c+C.length+card A≤countIn G (verts C)+contacts G A (verts C)+countIn G A+n at hu
  rw [eraseCount G A x,hz,contacts_step G ha hx,←h.count] at hu
  have hs := activeSpace G (verts C)
  change card (verts C)+card A≤n at hs
  rw [cardList h.best.1.2.1] at hs
  have he := missingEq G (verts C)
  rw [←h.loss,cardList h.best.1.2.1] at he
  have hw := h.space
  have h₁ := removeOneCard hx
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show card A≤w by omega)
  rw [ht,←h₁,Nat.mul_add (2*r+1),Nat.mul_succ (2*r+1)]
  have := Nat.mul_le_mul_right t (show 2≤2*r+1 by omega)
  omega

end
end MixedForest
