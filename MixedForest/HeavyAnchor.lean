import MixedForest.Opposed

/-! # One high row per component in the almost alternating case -/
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


theorem twoPrices {A : VSet n} (G : Graph n) (ha : apart A B) (ha' : apart A U)
    (hc : ∀ x, A x → card (into G B x)+card (into G U x)≤k) :
    contacts G A B+contacts G A U≤k*card A := by
  by_cases he : ∃ x,A x
  · obtain ⟨x,hx⟩ := he
    have hl : card (without A x)<card A := by have := removeOneCard hx;omega
    have hs := twoPrices G
      (show apart (without A x) B from fun _ hi => ha _ hi.1)
      (show apart (without A x) U from fun _ hi => ha' _ hi.1)
      (fun _ hi => hc _ hi.1)
    have := hc _ hx
    rw [contacts_step G ha hx,contacts_step G ha' hx,←removeOneCard hx,Nat.mul_succ]
    omega
  have h : noCross G A B := fun x _ hx _ _ => he ⟨x,hx⟩
  have h' : noCross G A U := fun x _ hx _ _ => he ⟨x,hx⟩
  rw [h.zero,h'.zero];omega
termination_by card A

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem oneMarkShape (hd : 2≤d) (hp : b<p) :
    p=b+1 ∧ ((s=2 ∧ q=3 ∧ d=2 ∧ 6≤p) ∨ (s=2 ∧ q=4 ∧ d=3 ∧ 8≤p) ∨
    (s=3 ∧ q=4 ∧ d=2 ∧ 8≤p)) := by
  have := h.dimensions
  have := h.range
  have := h.spacing
  have := h.stronger (by omega)
  omega

theorem outsidePrice (hd : 2≤d) (hp : b<p) (hA : A=into R (verts C) x)
    (hU : U=diffV (verts C) A) :
    countIn R U≤s-2 ∧
    2*countIn R (diffV (free u v) (verts C))+
      contacts R (diffV (free u v) (verts C)) (verts C)+
      contacts R (diffV (free u v) (verts C)) U≤p*(w+d) := by
  subst A U
  let A := into R (verts C) x
  let U := diffV (verts C) A
  have hs := h.oneMarkShape hd hp
  have hh := h.dimensions
  have ha : inside A (verts C) := fun _ hi => hi.1
  have hn : card A=p := h.count.symm
  have hU : inside U (verts C) := diff_in _ _
  obtain ⟨g,_,rfl,hg,_,hc⟩ := h.charge
  let L := unionV (forward f A) (forward g A)
  let z := card (diffV (forward f A) (forward g A))
  have hz : z=s-2 := by
    have hr := hc.room rfl
    by_cases h₀ : 2*p=C.length
    · unfold z A;omega
    have hj := gapPresent h.orbit ha (I:=forward f A) (B:=forward g A)
      rfl rfl hg (by omega) (by omega)
    unfold z A at *
    omega
  obtain ⟨hi,hj,hl,he⟩ := hc.shell (w:=z) rfl (U:=L) rfl
  have hL : L=U := insideEq (fun _ hx => ⟨hi _ hx,fun hm => hj _ hm hx⟩)
    (by have := cardSubtract ha;unfold U;omega)
  refine ⟨?_,?_⟩
  · change countIn R U≤_
    rw [←hL]
    rcases show z=0 ∨ z=1 by omega with hx|hx <;> rw [hx] at he <;> omega
  have light (i) (hi : diffV (free u v) (verts C) i) :
      card (into R U i)=0 ∨ card (into R (verts C) i)+card (into R U i)≤p-d := by
    by_cases h₀ : card (into R U i)=0
    · exact .inl h₀
    obtain ⟨a,ha⟩ := cardPos (show 0<card (into R U i) by omega)
    have hv := (h.flankBound (g:=g) hg hi ⟨hU _ ha.1,ha.2⟩ (hL.symm ▸ ha.1 : L a)).2
    have := cardMono (show inside (into R U i) (into R (verts C) i) from
      fun _ hi => ⟨hU _ hi.1,hi.2⟩)
    omega
  have hv := h.weightedCap hU hd (k:=p) (by omega) (a:=1) (r:=1)
  simp only [Nat.one_mul] at hv
  apply hv
  intro V ha' hV hE
  have ha₀ : apart V (verts C) := fun _ hi => (ha' _ hi).2
  have ha₁ : apart V U := fun _ hi hm => ha₀ _ hi (hU _ hm)
  obtain ⟨i,hi,hl⟩ : ∃ i,V i ∧ ∀ j, without V i j →
        card (into R (verts C) j)+card (into R U j)≤p-d := by
    by_cases hn : ∃ i,V i ∧ p-d<card (into R (verts C) i)+card (into R U i)
    · obtain ⟨i,hi,hh'⟩ := hn
      refine ⟨i,hi,fun j hj => ?_⟩
      have := light i (ha' _ hi)
      have := light j (ha' _ hj.1)
      have := h.connectedCap ha' hV hj.1 hi hj.2
      omega
    obtain ⟨i,hi⟩ := hV.1
    exact ⟨i,hi,fun j hj => Nat.le_of_not_gt fun h' => hn ⟨j,hj.1,h'⟩⟩
  have hm := twoPrices (B:=verts C) (A:=without V i) (U:=U) R (fun _ hi => ha₀ _ hi.1) (fun _ hi => ha₁ _ hi.1) hl
  have ht := light i (ha' _ hi)
  have := h.cap (ha' _ hi)
  have hb := congrArg (· * card (without V i)) (Nat.sub_add_cancel (show d≤p by omega))
  rw [Nat.add_mul] at hb
  rw [contacts_step R ha₀ hi,contacts_step R ha₁ hi,←removeOneCard hi,Nat.mul_succ]
  rw [←removeOneCard hi,Nat.mul_succ] at hE
  omega

theorem anchorPrice (hd : 2≤d) (hp : b<p)
    (hA : A=into R (verts C) x) (hY : Y=diffV (free u v) A) :
    4≤w ∧ card Y=b+q+w ∧ holes R A Y+10≤2*card Y := by
  have hs := h.oneMarkShape hd hp
  obtain ⟨hk,hu⟩ := h.outsidePrice hd hp hA rfl
  have h₀ := h.toEdgeResidual.params
  have he : E≤p*(w+d) := by rw [h.exterior];omega
  have hw : 4≤w := by
    apply Classical.byContradiction;intro hw
    have hj := h.prices.2
    rw [firstTax,ite_eq_right (by omega)] at hj
    have hc := h.chord (k:=s-2) (by omega)
    have hv := Nat.mul_le_mul_left p (show w≤3 by omega)
    have ht := twiceChoose p
    obtain ⟨hp',h'⟩ := hs
    rcases h' with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
    all_goals
      simp only [Nat.mul_add] at he
      simp at hc
      have : 12*p≤p*p+36 := by obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 6≤p by omega); rw [hr];simp only [Nat.add_mul,Nat.mul_add];omega
      omega
  have hn : card A=p := by rw [hA,←h.count]
  have ha : inside A (verts C) := by rw [hA];exact fun _ hi => hi.1
  have hf : inside A (free u v) := fun _ hi => h.insideC _ (ha _ hi)
  have ht : apart A Y := by rw [hY];exact fun _ hi hj => hj.2 hi
  have hm := cardSubtract hf
  rw [←hY] at hm
  have hμ : card Y=b+q+w := by omega
  have hU : inside (diffV (verts C) A) Y := by
    rw [hY];exact fun _ hi => ⟨h.insideC _ hi.1,hi.2⟩
  have hV : diffV Y (diffV (verts C) A)=diffV (free u v) (verts C) := by
    rw [hY];funext i;apply propext;unfold diffV;have := ha i;grind
  have hi := splitRect R hU
  rw [hV,contacts_comm] at hi
  have hX := contacts_split R ha (show apart (verts C) (diffV (free u v) (verts C))
    from fun _ hi hj => hj.2 hi)
  rw [contacts_comm R (diffV (free u v) (verts C)) (verts C),hX,contacts_comm R A _,contacts_comm R (diffV (verts C) A) _] at hu
  have hz := splitRect R hf
  rw [←hY] at hz
  have ht' := holesTotal R ht
  have hb := h.floor
  have hd' := countCap R A
  have hC := splitExact (show b≤card (free u v) by omega)
  have hj : chooseTwo (card A)+card A*card Y=splitValue (card (free u v)) b+card Y := by
    rw [show card A=b+1 by omega] at *
    rw [←hm,Nat.mul_add b (b+1) (card Y)] at hC
    rw [←hm,Nat.add_mul,Nat.one_mul]
    have := twiceChoose (b+1)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  have hl := contactsBound R (show apart A (diffV (verts C) A) from fun _ hi hj => hj.2 hi)
  have hk' := contacts_split R hU (show apart Y A from fun i hi hj => ht i hj hi)
  rw [hV,contacts_comm R Y A,contacts_comm R (diffV (verts C) A) A] at hk'
  have hm' : card (diffV (verts C) A)+(w+d)=card Y := by
    have := cardSubtract ha
    have := h.dimensions
    omega
  have hy := congrArg (card A * ·) hm'
  rw [Nat.mul_add,hn] at hy
  rw [hn] at hl ht' hj hd'
  rw [reserveMargin,ite_eq_right (by omega)] at hb
  exact ⟨hw,hμ,by omega⟩

end EdgeCycle

end
end MixedForest
