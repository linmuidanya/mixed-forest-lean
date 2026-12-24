import MixedForest.ThinFloor

/-! # Two genuine beginnings from disjoint gaps -/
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

def gapRows (C : WalkList n) (A I B : VSet n) :=
  diffV (verts C) (unionV A (middleRows I B))

theorem gapSep : apart (gapRows C A I B) (regularPool C I B) :=
  fun _ hi hh => hh.elim (fun h => h hi.1) (fun h => hi.2 (.inr h))

theorem gapOff : inside (gapRows C A I B) (outside A) := fun _ hi h => hi.2 (.inl h)


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem gapStart (hi : diffV I B i) :
    gapRows C A I B i ∧ gapRows C A I B (f i) ∧ ¬I (f i) ∧
    ∃a,A a ∧ f a=i ∧ adj G i a := by
  have hh := sp.cost.inI _ hi.1
  have ha : ¬A i := fun h => sp.cost.leftGap _ h hi.1
  have he := sp.notAhead hh ha
  refine ⟨⟨hh,fun h => h.elim ha (fun h => hi.2 h.2)⟩,⟨sp.turn.step hh,
    fun h => h.elim (sp.notNext hh hi.2) (fun h => he h.1)⟩,he,?_⟩
  obtain ⟨a,hj,rfl⟩ := (show forward f A i by rw [←sp.ahead];exact hi.1)
  exact ⟨a,hj,rfl,adjSym (sp.turn.beside (sp.cost.inA _ hj))⟩

theorem twin (hw : 2≤w) : Starts G A (gapRows C A I B) (allV n) 0 := by
  obtain ⟨i,j,hi,hj,hn⟩ := twoVerts (show 2≤card (diffV I B) by rwa [sp.breaks])
  obtain ⟨h₁,h₂,h₃,a,ha,he,he'⟩ := sp.gapStart hi
  obtain ⟨h₄,h₅,h₆,z,hz,hv,hv'⟩ := sp.gapStart hj
  exact .two h₂ h₁ h₅ h₄ (adjSym (sp.turn.beside h₁.1)) (adjSym (sp.turn.beside h₄.1))
    (fun h => hn (sp.turn.inject h₁.1 h₄.1 h)) (fun h => h₃ (h.symm ▸ hj.1))
    (fun h => h₆ (h ▸ hi.1)) hn he' hv' ha hz trivial trivial
    (fun h => hn (he.symm.trans ((congrArg f h).trans hv)))

end Spine

theorem NoPairCase.startsActual (h : NoPairCase c F q b η) (hq : 2≤q)
    (he : evenCount F≤2) (hr : rep c G) (ha : card A=b) (hy : inside Y (outside A))
    (ht : Starts G A Y (allV n) η) (hs : inside V (outside A)) (hv : apart Y V)
    (hf : ∀i,A i → 2≤card (into G V i))
    (hc : ∀ B,inside B A → card B+η≤2 → ∀ i,A i → HasMate G V (without (diffV A B) i) i)
    (hh : Roomy G A V (card A+q) (2*q)) : False := by
  obtain ⟨K,B,J,L',m,hK,_,_,hb,hx,hn⟩ := h.launch he hr ha hy ht
  have hi : inside V (diffV (outside A) K) :=
    fun i h => ⟨hs i h,fun h' => hv _ (hK _ h') h⟩
  apply hn;apply hx.byRows hq
  · exact fun _ h => Nat.le_trans (hf _ h) (intoMono G _ hi)
  · intro i h
    obtain ⟨j,hj,x,h'⟩ := hc B hx.heads hb i h
    exact ⟨j,hj,x,sharedMore (fun _ h => h) hi h'⟩
  exact moreRoom (fun _ h => h) hi hh

theorem manyMates (hp : 4≤card A) (hx : V x) (he : ∀ i,A i → adj G i x)
    (B : VSet n) (_ : inside B A) (hb : card B+η≤2) (i) (hi : A i) :
    HasMate G V (without (diffV A B) i) i := by
  have := cardAfter A B
  have := cardMinAfter (diffV A B) i
  obtain ⟨j,hj⟩ := cardPos (show 0<card (without (diffV A B) i) by omega)
  exact ⟨j,hj,x,⟨hx,he i hi⟩,hx,he j hj.1.1⟩

theorem fullRoom (hh : fullCut G A V) (h₀ : card A+q≤card V) :
    Roomy G A V (card A+q) (2*q) := by
  intro j hj hh' T ht
  have := cardAfter V T
  obtain ⟨i,hi,h'⟩ := cardPos (show 0<card (diffV V T) by omega)
  have hi' := cardMono (show inside A (into G A i) from
    fun _ h => ⟨h,adjSym (hh _ _ h hi)⟩)
  exact ⟨i,hi,h',by unfold rowNeed;omega⟩

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem aboveFloor (hp : p=b) : 2*b+2<C.length := by
  have hl := h.lower
  apply Nat.lt_of_le_of_ne hl;intro he
  have hd := he.symm
  obtain ⟨hh,_,_,_,_,_,_,_,hw⟩ := h.floorPrice hp hd
  rcases hw with hw|⟨hw,hη,hp',ht,hn⟩
  · exact h.floorOne hp hd hw
  obtain ⟨_,ho,hr,hrow⟩ := h.sparseMain hp hd
  have h₀ := h.trace.cost.marks
  have ha : card A=b := h₀.trans hp
  have h₁ := cardOutside (verts C)
  have := h.lengths
  have h₂ : card A+q≤card W := by rw [ho];omega
  have hu := h.confinedAtZero (by omega)
  have hg : fullCut G A W := by
    intro i j hi hj
    have hj' := hrow j hj
    have he := h.fullMarks hu (by omega) hj (by omega)
    rw [he] at hi;exact adjSym hi.2
  have hy : inside W (outside A) :=
    fun _ hh ht => h.separation _ hh (h.trace.cost.inA _ ht)
  have hv : apart (gapRows C A I B) W := fun _ hh ht => h.separation _ ht hh.1
  refine h.toNoPairCase.startsActual h.multiple h.evens hr ha gapOff
    (by rw [hη];exact h.trace.twin (by omega)) hy hv ?_
    (manyMates (by omega) (h.chosen (by omega)) (fun _ hi => h.trace.toWitness hi)) (fullRoom hg h₂)
  intro i hi
  exact Nat.le_trans (show 2≤card W by omega)
    (cardMono (fun _ hv => ⟨hv,hg _ _ hi hv⟩))
end LastScene

end
end MixedForest
