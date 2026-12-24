import MixedForest.ConfinedCost

/-! # Passing from an internal board to a full representative after a prefix -/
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

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}
variable {h0 π g0 ν α β γ k₀ : Nat}

def freeAfter (A K : VSet n) := diffV (outside A) K

theorem freeAfterSize (ha : apart K A) :
    card (freeAfter A K)+card A+card K=n := by
  have hh := cardSubtract (show inside K (outside A) from ha)
  have := cardOutside A
  unfold freeAfter;omega

theorem threeMembers (hx : S x) (hy : S y) (hz : S z)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : 3≤card S := by
  have := removeOneCard hx
  have := removeOneCard (show without S x y from ⟨hy,Ne.symm hxy⟩)
  have := hallCardPos (show without (without S x) y z from ⟨⟨hz,Ne.symm hxz⟩,Ne.symm hyz⟩)
  omega

theorem sharedMore (hs : subgraph G H) (ha : inside S V)
    (hh : shared G S i j x) : shared H V i j x := by
  rcases hh with ⟨⟨hx,e,he,h⟩,_,e',he',h'⟩
  exact ⟨⟨ha _ hx,e,he,hs _ h⟩,ha _ hx,e',he',hs _ h'⟩

theorem morePartners (hs : subgraph G H) (ha : inside S V)
    (hh : TwoPartners G A S) : TwoPartners H A V := by
  intro i hi j hj
  obtain ⟨z,hz,x,hx⟩ := hh _ hi _ hj
  exact ⟨z,hz,x,sharedMore hs ha hx⟩

theorem moreRoom (hs : subgraph G H) (ha : inside S V)
    (hh : Roomy G A S m k) : Roomy H A V m k := by
  intro j hj hj' T ht
  obtain ⟨i,hi,h₁,h₂⟩ := hh _ hj hj' T ht
  exact ⟨i,ha _ hi,h₁,by have := fewerInto A i hs;omega⟩

theorem NoPairCase.shortStart (h : NoPairCase c F q b η)
    (h₀ : 2≤q) (hr : rep c R) (hs : subgraph H R)
    (hk : K=verts [y,z]) (he : adj R y z) (hi : A i) (ha : adj R z i)
    (hb : card A=b+1) (hd : apart K A)
    (hf : ∀ i,A i → 2≤card (into H (freeAfter A K) i))
    (ht : TwoPartners H A (freeAfter A K))
    (hg : Roomy H A (freeAfter A K) (card A+q) (2*q)) : False := by
  have hK : card K=2 := by
    rw [hk,cardList (show [y,z].Nodup by simpa using adjNe he)];rfl
  have hh : pathOn R K [y,z] := path2 (by rw [hk];simp [verts]) (by rw [hk];simp [verts]) he
  exact h.byOnePrefix h₀ hr hh (.inl rfl) rfl hi ha (by simp [hb];omega)
    (fun _ hi h' => h'.1 hi) (fun _ hi h' => h'.elim (hd _ hi) (fun h => h.2 hi))
    (by have := h.params;have := freeAfterSize hd;omega)
    (fun i hi => Nat.le_trans (hf i hi) (fewerInto _ _ hs))
    (morePartners hs (fun _ h => h) ht) (moreRoom hs (fun _ h => h) hg)


theorem carryAdj (hs : subgraph G H) (he : adj G x y) : adj H x y := by
  obtain ⟨e,h,h'⟩ := he;exact ⟨e,h,hs _ h'⟩

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem toWitness (hi : A i) : adj G i x := by
  rw [sp.anchor] at hi;exact adjSym hi.2

theorem poolAway : apart (regularPool C I B) A := by
  rintro _ (h|h) hv
  · exact h (sp.cost.inA _ hv)
  exact sp.cost.leftGap _ hv h.1

theorem afterGap (hi : A i) (hz : ¬B (f i))
    (hk : K=verts [f (f i),f i]) :
    apart K A ∧ inside (regularPool C I B) (freeAfter A K) ∧
    ∀ j,A j → 2≤card (into G (freeAfter A K) j) := by
  have hu := sp.cost.inA _ hi
  have hv := sp.turn.step hu
  have h₀ : I (f i) := by rw [sp.ahead];exact ⟨_,hi,rfl⟩
  have h₁ : ¬A (f i) := fun h => sp.cost.leftGap _ h h₀
  have h₂ := sp.notNext hv hz
  have h₃ : ¬I (f (f i)) := sp.notAhead hv h₁
  have hp : inside (regularPool C I B) (freeAfter A K) := by
    intro a ha;refine ⟨sp.poolAway _ ha,?_⟩
    rw [hk];simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl)
    · exact ha.elim (fun h => h (sp.turn.step hv)) (fun h => h₃ h.1)
    exact ha.elim (fun h => h hv) (fun h => hz h.2)
  refine ⟨?_,hp,?_⟩
  · intro a ha
    rw [hk] at ha;simp only [verts,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact h₂
    exact h₁
  intro j hj
  have hh : ∃v,verts C v ∧ freeAfter A K v ∧ adj G j v := by
    by_cases he : j=i
    · subst j
      obtain ⟨v,hv',he⟩ := (show forward f B i by rwa [sp.behind])
      have ha := sp.cost.inJ _ hv'
      refine ⟨v,ha,⟨fun h => sp.cost.rightGap _ h hv',?_⟩,?_⟩
      · rw [hk];simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
        rintro (h|h)
        · exact (sp.turn.noReturn hu (k:=3) (by decide) (by have := sp.wide;omega))
            (show f (f (f i))=i from (congrArg f h.symm).trans he)
        exact hz (h ▸ hv')
      rw [←he];exact adjSym (sp.turn.beside ha)
    have ha := sp.cost.inA _ hj
    have h₄ : I (f j) := by rw [sp.ahead];exact ⟨_,hj,rfl⟩
    refine ⟨_,sp.turn.step ha,⟨fun h => sp.cost.leftGap _ h h₄,?_⟩,sp.turn.beside ha⟩
    rw [hk];simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
    exact fun h => h.elim (fun hh => h₃ (hh ▸ h₄)) (fun hh => he (sp.turn.inject ha hu hh))
  obtain ⟨v,hv,hf,he⟩ := hh
  apply Nat.lt_of_not_ge;intro hn
  have hx : freeAfter A K x := hp _ (.inl sp.out)
  have he' := unitSame hn (show into G (freeAfter A K) j v from ⟨hf,he⟩)
    ⟨hx,sp.toWitness hj⟩
  exact sp.out (he' ▸ hv)

end Spine
namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem spareBroken (hp : p=b+1) (hd : 2*p<C.length) : False := by
  have h₀ := h.trace
  have hh := h₀.positive (by omega) hd
  obtain ⟨y,hy,hz⟩ := cardPos (show 0<card (diffV I B) by rwa [h₀.breaks])
  rw [h₀.ahead] at hy
  obtain ⟨i,hi,rfl⟩ := hy
  have he := h.orbit.beside (h₀.cost.inA _ hi)
  have he' := h.orbit.beside (h.orbit.step (h₀.cost.inA _ hi))
  obtain ⟨hk,hs,hf⟩ := h₀.afterGap hi hz rfl
  have hr := h.lift
  apply h.toNoPairCase.shortStart h.multiple hr.full hr.lift rfl
    (carryAdj hr.lift (adjSym he')) hi (carryAdj hr.lift (adjSym he))
    (h₀.cost.marks.trans hp) hk hf
  · exact allPartner (by rw [h₀.cost.marks];have := h.params;have := h.multiple;omega)
      (hs _ (.inl h₀.out)) (fun _ hi => h₀.toWitness hi)
  rw [h₀.cost.marks];exact h.spareClear hp hd hs
end LastScene

end
end MixedForest
