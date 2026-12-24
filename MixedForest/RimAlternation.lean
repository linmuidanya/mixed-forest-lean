import MixedForest.RimDistance

/-! # Alternating contact sets and the two shortened odd components -/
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


theorem twoOddBlock (hf : IsMixed F) (h₂ : 2∈F) (ho : 2≤oddCount F) :
    ∃ t J, F.Perm (2::(2*t+1)::J) ∧ 1≤t ∧ 2≤J.sum := by
  obtain ⟨k,hk,hh⟩ := hf.2.1
  have hl := hf.1 _ hk
  have hp := (List.perm_cons_erase h₂).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (by omega : k≠2)).mpr hk)).cons 2)
  let J := (F.erase 2).erase k
  change F.Perm (2::k::J) at hp
  refine ⟨k/2,J,by rw [show 2*(k/2)+1=k by omega];exact hp,by omega,?_⟩
  have ht := (perm_parameters hp).2.1
  clear_value J
  cases J with
  | nil => simp [oddCount,hh] at ht;omega
  | cons i J =>
    have := hf.1 i (hp.mem_iff.mpr (by simp))
    rw [List.sum_cons];omega

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem parityLoss (hd : d=1) (hy : diffV (free u v) (verts C) y) (he : x≠y)
    (ha : inside (into R (verts C) x) T) (hi : inside (into R (verts C) y) T)
    (ht : ∀ i, T i → T (f (f i))) : p+card (into R (verts C) y)≤card T := by
  have ho := h.odds
  obtain ⟨t,J,hp,ht',hj⟩ := twoOddBlock h.mixed h.pair (by have := h.range;omega)
  let A := forward (jump f (2*t)) (into R (verts C) x)
  have hv : inside A T := by
    rintro _ ⟨j,hj,rfl⟩
    exact jumpSame ht (ha _ hj) t
  have hh : apart A (into R (verts C) y) := by
    rintro _ ⟨j,h₁,rfl⟩ h₂
    exact h.separated hd hp (by omega) hj ⟨h.peak.1,h.peak.2.1⟩ hy he h₁ h₂.2
  have hu := cardMono (show inside (unionV A (into R (verts C) y)) T from
    fun _ hi' => hi'.elim (hv _) (hi _))
  have hh' : card A=p := by rw [h.count];exact h.orbit.jumpCard (fun _ h => h.1) _
  rwa [sizeDisjoint hh,hh'] at hu

theorem alternateRow (hd : d=1) (ha : 2*p=C.length)
    (hy : diffV (free u v) (verts C) y) (he : x≠y) :
    card (into R (verts C) y)=0 := by
  let A := into R (verts C) x
  have hm := h.dimensions
  have hx : diffV (free u v) (verts C) x := ⟨h.peak.1,h.peak.2.1⟩
  have hs : ∀ i, A i → ¬A (f i) := fun i hi hh => h.banAdjacent hd hx hx hi hh.2
  have hh : inside A (verts C) := fun _ hi => hi.1
  have hl : C.length≤2*card A := by change C.length≤2*card (into R (verts C) x);rw [←h.count];omega
  have hu : inside (into R (verts C) y) A := by
    intro i hi
    exact (h.orbit.coverAt hh hs hl hi.1).resolve_right
      (fun hv => h.banAdjacent hd hy hx hi hv.2)
  have := h.parityLoss hd hy he (show inside A A from fun _ i => i) hu
    (h.orbit.opposite hh hs hl)
  rw [show card A=p from h.count.symm] at this
  omega

theorem alternatePrice (hd : d=1) (ha : 2*p=C.length) : 2*E≤2*p+3*w := by
  let A := attached R (free u v) (verts C)
  have hx : A x := by
    have hp : 0<card (into R (verts C) x) := by rw [←h.count];have := h.dimensions;omega
    obtain ⟨z,hz⟩ := cardPos hp
    exact ⟨⟨h.peak.1,h.peak.2.1⟩,z,hz⟩
  have hu : card A≤1 := by
    apply Nat.le_trans (cardMono (T:=verts [x]) ?_)
    · rw [cardList (by simp)];simp
    rintro y ⟨hy,z,hz⟩
    apply List.mem_singleton.mpr
    apply Classical.byContradiction;intro hn
    have ht := h.alternateRow hd ha hy (Ne.symm hn)
    have h₁ := removeOneCard (show into R (verts C) y z from hz)
    omega
  obtain ⟨l,z,e,hm,he,hz,hl⟩ := h.layers (by omega) A rfl
  specialize hl hd
  rw [hd] at hz hm
  have hp := h.pairCost (by omega) A rfl (k:=2*p) (by omega) (by omega)
  have := Nat.mul_le_mul_left (2*p) hu
  have := removeOneCard hx
  omega

theorem longerBreak (hd : d=1) (hl : C.length=2*p+2) (hp : 3≤p)
    (hc : EndsCharge R (verts C) (into R (verts C) x) I B p)
    (hg : ∀ i∈C, f (g i)=i) (hi : I=forward f (into R (verts C) x))
    (hb : B=forward g (into R (verts C) x)) (hr : card (diffV I B)=1)
    (hE : p*(w+1)≤E+2) : False := by
  let T := diffV (verts C) (unionV I B)
  have hh := h.dimensions
  obtain ⟨ha,_,ht,_⟩ := hc.net hr (T:=T) rfl
  have hf : ∀ i, T i → T (f (f i)) := h.orbit.singleBreak hg hi hb hc hr hl rfl rfl
  have hk : apart (diffV (free u v) (verts C)) (verts C) := fun _ hi => hi.2
  have hx : diffV (free u v) (verts C) x := ⟨h.peak.1,h.peak.2.1⟩
  have hy := (h.singletons hd (by omega) (by omega : 2<p) hE).2
  rw [contacts_step R hk hx,←h.count] at hy
  have hm := removeOneCard hx
  have hu := contactsMax (G:=R) (B:=verts C) (A:=without (diffV (free u v) (verts C)) x)
    (fun _ h' => hk _ h'.1) (k:=1) (by
      intro y hv
      have hh' : inside (into R (verts C) y) T := by
        intro i hi'
        refine ⟨hi'.1,?_⟩
        rw [hi,hb]
        exact fun hu => (h.flankBound hg hv.1 hi' hu).1 hd
      have := h.parityLoss hd hv.1 (Ne.symm hv.2) ha hh' hf
      omega)
  rw [←hm,Nat.mul_succ] at hy
  have := Nat.mul_le_mul_left p (show 2≤card (without (diffV (free u v) (verts C)) x) by
    have := h.spare;omega)
  have := Nat.mul_le_mul_right (card (without (diffV (free u v) (verts C)) x)) hp
  have := h.spare
  omega
end EdgeCycle


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F 2 b η w R u v C f x s d p μ E)
include h

theorem atMostBudget (hb : 3≤b) : p≤b := by
  have hs := h.dimensions
  have ht := h.toEdgeResidual.params
  have := h.spacing
  apply Nat.le_of_not_gt;intro hp
  have ha := h.alternatePrice (by omega) (by omega)
  have hx := h.chord (k:=0) (by omega)
  have hc := h.prices
  rw [show s=2 by omega,show d=1 by omega] at hc
  have hf := hc.1
  unfold reserveMargin at hf
  simp only [ite_true] at hf
  have hz := hc.2
  have hm : chooseTwo (b+2) = chooseTwo p + p := by
    rw [show b+2=p+1 by omega];have := twiceChoose p;have := twiceChoose (p+1);grind
  rw [hm,Nat.mul_succ] at hf
  have hw := Nat.mul_le_mul_right w hb
  have hh := Nat.mul_le_mul (show 0≤b-3 by omega) (show 2≤w by omega)
  have hy : 3≤b → 3*w+2*(b-3)≤b*w := by
    intro _
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hb
    have := Nat.mul_le_mul_left l (show 2≤w by omega)
    rw [hl,Nat.add_mul];omega
  specialize hy hb
  simp at hx
  have hw' := Nat.mul_le_mul_left 3 (show 2≤w by omega)
  have he : b≤4 := by omega
  have mw : w≤4 := by omega
  have hl' := twiceChoose p
  have h₁ := Nat.mul_le_mul (show 4≤p by omega) (show 4≤p by omega)
  have : 8*p≤p*p+16 := by obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 4≤p by omega); rw [hi];grind
  unfold firstTax at hz
  split at hz <;> omega
end EdgeCycle

end
end MixedForest
