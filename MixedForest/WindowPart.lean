import MixedForest.SpareNeighbor

/-! # Selecting crossing representatives without changing the main part -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

theorem outsideSize (hi : internalRep c 𝒯 G) (hs : S∈𝒯)
    (hf : crossCount c 𝒯+1≤𝒯.length) :
    crossCount c 𝒯 ≤ card (outside S) := by
  have ht := hi.1
  have hU : ∀ x, outside S x ↔ ∃ B ∈ 𝒯.erase S, B x := by
    intro x
    constructor
    · intro hx
      obtain ⟨B,hs,hx'⟩ := ht.2.2.1 x
      exact ⟨B,ht.1.mem_erase_iff.mpr ⟨by intro h;subst B;exact hx hx',hs⟩,hx'⟩
    rintro ⟨B,ht',hx⟩
    obtain ⟨hne,h⟩ := ht.1.mem_erase_iff.mp ht'
    exact ht.2.2.2 B h S hs hne _ hx
  have he : forest (fun _ : Edge n => False) := by
    intro P hp
    have := hp.1
    have h := indexAdj (dcOpen hp).1.2.2.2 hp.2.1
      (List.getElem?_eq_getElem (show 0<P.length by omega))
      (List.getElem?_eq_getElem (show 0+1<P.length by omega))
    exact (h.choose_spec.2).elim
  have := (forestPartSum ht he (ht.1.erase S) (fun _ h => List.mem_of_mem_erase h) hU).1
  rw [List.length_erase_of_mem hs] at this
  omega

theorem crossingExtension (hi : internalRep c 𝒯 G) :
    ∃ R, rep c R ∧ subgraph G R ∧ ∀ e,R e → G e ∨ crossing 𝒯 e := by
  have aux (l : List (Edge n)) : ∃ R, rainbow c R ∧ subgraph G R ∧
      (∀ e,R e → G e ∨ crossing 𝒯 e) ∧ ∀ e ∈ l, ∃ f, R f ∧ c f = c e := by
    induction l with
    | nil => exact ⟨G,hi.2.1,fun _ h => h,fun _ h => .inl h,by simp⟩
    | cons e l ih =>
      obtain ⟨R,hr,hs,hx,ha⟩ := ih
      by_cases ht : ∃ f,R f ∧ c f=c e
      · refine ⟨R,hr,hs,hx,?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · exact ht
        exact ha _ hd
      have hc : c e∈colors c (crossing 𝒯) := by
        apply Classical.byContradiction;intro hn
        obtain ⟨f,hf,he⟩ := hi.2.2.2.2 e hn
        exact ht ⟨f,hs _ hf,he⟩
      obtain ⟨f,hf,he⟩ := (memColors _).mp hc
      refine ⟨fun d => d=f ∨ R d,rainbowOf ?_,fun _ h => .inr (hs _ h),?_,?_⟩
      · intro u v hu hv hcol
        rcases hu with rfl|hu <;> rcases hv with rfl|hv
        · rfl
        · exact False.elim (ht ⟨_,hv,hcol.symm.trans he⟩)
        · exact False.elim (ht ⟨_,hu,hcol.trans he⟩)
        exact repInject hr hu hv hcol
      · rintro _ (rfl|h)
        · exact .inr hf
        exact hx _ h
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ⟨_,.inl rfl,he⟩
      obtain ⟨v,hv,hv'⟩ := ha _ hd
      exact ⟨v,.inr hv,hv'⟩
  obtain ⟨R,hr,hs,hx,ha⟩ := aux (completeEdges n)
  exact ⟨R,⟨hr,fun e => ha e (allEdges _)⟩,hs,hx⟩


def partCost (R : Graph n) (S : VSet n) :=
  countIn R (outside S)+contacts R (outside S) S

structure Reach (c : Coloring n) (G R : Graph n) (S : VSet n) (d : Nat) : Prop where
  full : rep c R
  lift : subgraph G R
  agree : ∀ e,R e → endsIn S e → G e
  joined : connected G S
  external : 2*partCost R S≤(d+1)*card (outside S)
  across : contacts R (outside S) S≤card (outside S)

theorem ShortWindow.partRep (h : ShortWindow c F q b η 𝒯 G C)
    (hd : C.length+d+2=F.sum) :
    ∃ S R, S∈𝒯 ∧ inside (verts C) S ∧ Reach c G R S d := by
  obtain ⟨S,hs,hi⟩ := partContains h.repr (cycleVertexTwoConnected h.best.1).2.1
  obtain ⟨R,hr,hsub,hc⟩ := crossingExtension h.repr
  have hm (e) (he : R e) (ht : endsIn S e) : G e :=
    (hc _ he).resolve_right (fun hx => hx ⟨S,hs,ht⟩)
  refine ⟨S,R,hs,hi,hr,hsub,hm,h.repr.2.2.1 S hs,?_,?_⟩
  · have ht := h.params;have := h.upper
    have hp : cycleOn G S C := ⟨h.best.1.1,h.best.1.2.1,hi,h.best.1.2.2.2⟩
    have he := (noStringOf h.mixed h.avoids).offPart (by omega) h.repr hs h.tight
      (dcOpen hp).1 (d:=d+1) (by omega) (by omega)
    have hz : countIn G S≤countIn R S := monoCount hsub _
    have hw : UsesColors c=countIn R S+partCost R S := by
      rw [←repSize hr,contactsAll R S];unfold partCost;omega
    rw [show n-card S=card (outside S) by have := cardOutside S;omega] at he
    omega
  apply Nat.le_trans _ (outsideSize h.repr hs h.tight)
  apply Nat.le_trans _ (rainbowCrossCount (P:=𝒯) hr.1).1
  apply monoSize
  rintro e ⟨hr',ha⟩
  refine ⟨hr',?_⟩
  rcases hc e hr' with he|he
  · have ht : ∃ T∈𝒯, endsIn T e := Classical.byContradiction
      (fun hn => (h.repr.2.2.2.1 _ he).1 hn)
    obtain ⟨T,ht,ht'⟩ := ht
    rcases ha with ha|ha
    · by_cases hS : S=T
      · subst T;exact (ha.1 ht'.1).elim
      exact (h.repr.1.2.2.2 S hs T ht hS _ ha.2 ht'.2).elim
    by_cases hS : S=T
    · subst T;exact (ha.2 ht'.2).elim
    exact (h.repr.1.2.2.2 S hs T ht hS _ ha.1 ht'.1).elim
  exact he

namespace Reach
variable (h : Reach c G R S d)
include h

theorem insideCount (ha : inside A S) : countIn R A=countIn G A := by
  apply Nat.le_antisymm _ (monoCount h.lift _)
  exact monoSize (fun _ he => ⟨h.agree _ he.1 ⟨ha _ he.2.1,ha _ he.2.2⟩,he.2⟩)

theorem inContacts (ha : inside A S) (hb : inside B S) :
    contacts R A B=contacts G A B := by
  apply Nat.le_antisymm _ (monoSize (fun _ he => ⟨h.lift _ he.1,he.2⟩))
  apply monoSize
  rintro e ⟨he,ht⟩
  refine ⟨h.agree _ he ?_,ht⟩
  rcases ht with ht|ht
  · exact ⟨ha _ ht.1,hb _ ht.2⟩
  exact ⟨hb _ ht.1,ha _ ht.2⟩

theorem account : UsesColors c=countIn G S+partCost R S := by
  rw [←repSize h.full,contactsAll R S,h.insideCount (fun _ h => h)]
  unfold partCost;omega


theorem budget (ha : inside A S) :
    countIn R (outside A)+contacts R (outside S) A =
      countIn G (diffV S A)+partCost R S ∧
    holes G A (diffV S A)+(card A-1)*card (outside S)≤holes R A (outside A) := by
  have ho : inside (outside S) (outside A) := fun i hs ha' => hs (ha _ ha')
  have hv : diffV (outside A) (outside S)=diffV S A := by
    funext i;apply propext;unfold diffV outside;grind
  have hz : apart (outside A) A := fun _ h ht => h ht
  have h₁ := contacts_split R ho hz
  rw [hv,h.inContacts (diff_in _ _) ha,contacts_comm G] at h₁
  have h₂ : contacts R (outside S) A≤card (outside S) := by
    apply Nat.le_trans _ h.across
    rw [contacts_comm R _ A,contacts_comm R _ S,
      contacts_split R ha (fun _ h hh => hh h)]
    omega
  constructor
  · have hh := h.account
    have he := contactsAll R A
    rw [repSize h.full,h.insideCount ha] at he
    rw [splitRect G ha] at hh
    omega
  have hx := holesOut R ha
  have ht := holesTotal R (show apart (outside S) A from fun _ ht hi => ht (ha _ hi))
  have he : holes R A (diffV S A)=holes G A (diffV S A) := by
    unfold holes;rw [h.inContacts ha (diff_in _ _)]
  by_cases hk : 1≤card A
  · have := congrArg (card (outside S)*·) (Nat.sub_add_cancel hk)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (card A-1)] at this
    omega
  rw [show card A-1=0 by omega,Nat.zero_mul]
  omega

theorem exterior (ha : inside A S) :
    countIn R (outside A)≤countIn G (diffV S A)+partCost R S := by
  have := (h.budget ha).1;omega

end Reach

end
end MixedForest
