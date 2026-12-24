import MixedForest.ReturnMarks

/-! # The common forbidden endpoints of an odd block -/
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

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem stayForbidden (hd : d=1) (hf : F.Perm (2::(2*a+1)::J)) (hl : 2≤a) (hu : 1<J.sum)
    (hg : ∀ i∈C, f (g i)=i)
    (hc : EndsCharge R (verts C) (into R (verts C) x) (forward f (into R (verts C) x))
      (forward g (into R (verts C) x)) p)
    (hr : card (diffV (forward f (into R (verts C) x)) (forward g (into R (verts C) x)))=r)
    (hy : diffV (free u v) (verts C) y) (he : x≠y) :
    card (into R (verts C) y)+r+2*p≤C.length+a*r ∧
    (a*r<p → card (into R (verts C) y)+r+p+2≤C.length) := by
  let A := into R (verts C) x
  let T := diffV (verts C) (unionV (forward f A) (forward g A))
  let Y := into R (verts C) y
  have hx : diffV (free u v) (verts C) x := ⟨h.peak.1,h.peak.2.1⟩
  obtain ⟨ha,_,ht,_⟩ := hc.net hr (T:=T) rfl
  have hy' : inside Y T := fun _ hi => ⟨hi.1,fun hw => (h.flankBound hg hy hi hw).1 hd⟩
  have hn := cardSubtract hy'
  have hi := h.orbit.jumpRetained (A:=A) (fun _ h => h.1) hg hr a
  have hv : ∀ i, stay A f a i → diffV T Y i ∧ diffV T Y (jump f (2*a) i) := by
    intro i hi
    exact ⟨⟨ha _ hi.1,fun h' => h.separated hd hf (by omega) hu hy hx he.symm h' hi.2.2⟩,
      ha _ hi.2,fun h' => h.separated hd hf (by omega) hu hx hy he hi.1 h'.2⟩
  have h₀ := cardMono (S:=stay A f a) (T:=diffV T Y) (fun i hi => (hv i hi).1)
  have h₁ : card A=p := h.count.symm
  change card A ≤ _ at hi
  have h₂ := h.dimensions
  change card Y+r+_≤_ ∧ (_ → card Y+_+_+_≤_)
  refine ⟨by omega,fun hj => ?_⟩
  have hs := perm_total hf
  rw [List.sum_cons,List.sum_cons] at hs
  have := h.orders
  obtain ⟨i,hi'⟩ := cardPos (show 0<card (stay A f a) by omega)
  have hz := h.orbit.noReturn (i:=i) hi'.1.1 (k:=2*a) (by omega) (by omega)
  have hv₀ := (hv i hi').1
  have hv₁ := (hv i hi').2
  have h₃ := removeOneCard hv₀
  have h₄ := removeOneCard (show without (diffV T Y) i (jump f (2*a) i) from ⟨hv₁,hz⟩)
  omega


theorem fullReturns (hd : d=1) (ht : 3∉F)
    (hg : ∀ i∈C, f (g i)=i)
    (hc : EndsCharge R (verts C) (into R (verts C) x) (forward f (into R (verts C) x))
      (forward g (into R (verts C) x)) p)
    (hr : card (diffV (forward f (into R (verts C) x)) (forward g (into R (verts C) x)))=r)
    (hy : diffV (free u v) (verts C) y) (he : x≠y)
    (hp : p=b) (hy' : card (into R (verts C) y)=p) : r=q := by
  obtain ⟨a,J,ha,hb,hf,hu⟩ := h.toEdgeResidual.shortest ht
  obtain ⟨hs,hl⟩ := h.stayForbidden hd hf ha hu hg hc hr hy he
  have hh := h.dimensions
  have := hc.room hr
  by_cases hq : q≤r
  · omega
  have hl' := Nat.mul_le_mul_left a (show r+1≤q by omega)
  rw [Nat.mul_succ] at hl'
  have hj := Nat.mul_le_mul_right (q-r) ha
  have hm := congrArg (a*·) (Nat.sub_add_cancel (show r≤q by omega))
  rw [Nat.mul_add] at hm
  specialize hl (by omega)
  omega

theorem commonBudget (hq : 3≤q) (hp : p=b) :
    d=1 ∧ ∃ L, L<w ∧ L<p ∧ p*(w+1)≤E+L := by
  have hh := h.dimensions
  have hl := h.stronger hq
  have hx := h.spare
  have he := h.underBudget hq (by omega)
  obtain ⟨hi,hj⟩ := h.prices
  have hc := h.chord (k:=s) (by omega)
  rw [hp] at hc
  rw [hp]
  have hr := twiceChoose b
  have hs := twiceChoose (b+s)
  rw [reserveMargin,ite_eq_right (show q≠2 by omega)] at hi
  rw [firstTax,ite_eq_right (by omega)] at hj
  rcases priceSplit hq h.range.2 hh.2.1 hh.2.2.1 h.gap with
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
  all_goals first | omega | skip
  · exact ⟨trivial,1,by omega,by omega,by omega⟩
  · have hw : 4≤w := by
      apply Classical.byContradiction;intro hw
      have := Nat.mul_le_mul_left b (show w≤3 by omega)
      have := Nat.mul_le_mul_right (b-7) (show 4≤b by omega)
      rw [Nat.mul_sub] at this
      omega
    exact ⟨trivial,3,by omega,by omega,by omega⟩


theorem balancedImpossible (hq : 3≤q) (ht : 3∉F) (hp : p=b) : False := by
  obtain ⟨hd,L,hL,hL',hE⟩ := h.commonBudget hq hp
  have hh := h.dimensions
  have hb := h.stronger hq
  obtain ⟨g,_,rfl,hg,hg',hc⟩ := h.charge
  have hx : diffV (free u v) (verts C) x := ⟨h.peak.1,h.peak.2.1⟩
  have ha : apart (diffV (free u v) (verts C)) (verts C) := fun _ hi => hi.2
  obtain ⟨hn,he⟩ := h.singletons hd (by omega) hL' hE
  let Y := without (diffV (free u v) (verts C)) x
  obtain ⟨y,hy,high⟩ : ∃ y, Y y ∧ card (into R (verts C) y)=p := by
    apply Classical.byContradiction;intro hu
    have hm := contactsMax (A:=Y) (B:=verts C) (G:=R) (k:=p-1)
      (fun _ hi => hi.1.2) (fun i hi => by
        have := h.cap hi.1
        have : card (into R (verts C) i)≠p := fun h => hu ⟨_,hi,h⟩
        omega)
    have hh' : card Y=w := by
      have := removeOneCard hx
      unfold Y;omega
    rw [contacts_step R ha hx,←h.count,←removeOneCard hx,Nat.mul_succ] at he
    change _ + _ ≤ contacts R Y (verts C)+p+L at he
    have h₁ := congrArg (·*card Y) (show p-1+1=p by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₁
    change p*card Y+p≤_ at he
    omega
  have hr := h.fullReturns hd ht hg hc rfl hy.1 (Ne.symm hy.2) hp high
  rw [show q=s by omega] at hr
  obtain ⟨_,ha,hc,hh',he⟩ := h.gapCut hp hc rfl hg' hr hn
    (fun _ hi _ hj => ⟨hj.1,fun hu => (h.flankBound hg hi hj hu).1 hd⟩)
  exact h.toEdgeResidual.closeGaps ha hc h.rangeS.1 h.rangeS.2 hh' he (by omega)

end EdgeCycle

end
end MixedForest
