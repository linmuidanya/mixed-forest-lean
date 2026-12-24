import MixedForest.OneChange

/-! # Selecting marks with repeated full contacts -/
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

def RepeatedMarks (G : Graph n) (C : WalkList n) (W : VSet n) (b : Nat) (A : VSet n) :=
  ∀ i,A i → 2≤card (into G (wholeRows G C W b) i)

structure ChoiceRoof (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (R : Graph n) (S W : VSet n)
    (x : Fin n) (f : Fin n → Fin n) (d : Nat) (A I B : VSet n)
    (w : Nat) (L : VSet n) (r : Nat) : Prop extends
    Roof c F q b η 𝒯 G C R S W x f d A I B w L r where
  twice : 2≤w
  repeatable : RepeatedMarks G C W b A
  economical : ∀ {y A' I' B' w' L' r'},
    Roof c F q b η 𝒯 G C R S W y f d A' I' B' w' L' r' →
    RepeatedMarks G C W b A' → w≤w'
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem sameOmission (hw : 2≤w) (hy : wholeRows G C W b y) (hz : wholeRows G C W b z)
    (hy' : diffV A (into G (verts C) y) i) (hz' : diffV A (into G (verts C) z) i) :
    inside (into G (verts C) y) (into G (verts C) z) := by
  intro j hj
  by_cases hh : A j
  · apply Classical.byContradiction;intro he
    have he' := unitSame (h.oneChange hz) hz' ⟨hh,he⟩
    exact hy'.2 (he'.symm ▸ hj)
  obtain ⟨u,hu⟩ := offWitness (h.trace.cost.marks.trans hz.2.symm) hz'
  have he := h.extraUnique hw hy hz (show diffV (into G (verts C) y) A j from ⟨hj,hh⟩) hu
  exact he.symm ▸ hu.1

theorem repeatedAfter (hw : 2≤w) (hi : A i)
    (hc : card (into G (wholeRows G C W b) i)+2≤card (wholeRows G C W b)) :
    ∃y,wholeRows G C W b y ∧ ¬into G (verts C) y i ∧ RepeatedMarks G C W b (into G (verts C) y) := by
  let X := diffV (wholeRows G C W b) (into G (wholeRows G C W b) i)
  have ht : 2≤card X := by
    have := cardAfter (wholeRows G C W b) (into G (wholeRows G C W b) i)
    unfold X;omega
  have hm : ∀ z,X z → diffV A (into G (verts C) z) i :=
    fun _ h => ⟨hi,fun h' => h.2 ⟨h.1,adjSym h'.2⟩⟩
  obtain ⟨y,hy⟩ := cardPos (show 0<card X by omega)
  refine ⟨y,hy.1,(hm y hy).2,?_⟩
  intro j hj
  apply Nat.le_trans ht;apply cardMono
  exact fun z hz => ⟨hz.1,adjSym (h.sameOmission hw hy.1 hz.1 (hm _ hy) (hm _ hz) j hj).2⟩

theorem selectMarks (hw : 2≤w) :
    ∃ y,wholeRows G C W b y ∧ RepeatedMarks G C W b (into G (verts C) y) := by
  by_cases he : RepeatedMarks G C W b A
  · exact ⟨x,h.own,h.trace.anchor ▸ he⟩
  have hf := h.wholeThree hw
  apply Classical.byContradiction;intro hn
  apply he
  intro i hi
  apply Nat.ge_of_not_lt;intro hh
  obtain ⟨y,hy,_,hr⟩ := h.repeatedAfter hw hi (by omega)
  exact hn ⟨y,hy,hr⟩

theorem pick (hw : 2≤w) :
    ∃ y A' I' B' w' L' r',
      Roof c F q b η 𝒯 G C R S W y f d A' I' B' w' L' r' ∧
      (w'=1 ∨ ChoiceRoof c F q b η 𝒯 G C R S W y f d A' I' B' w' L' r') := by
  let P (t : Nat) := ∃ y A' I' B' L' r',
    Roof c F q b η 𝒯 G C R S W y f d A' I' B' t L' r' ∧ RepeatedMarks G C W b A'
  obtain ⟨y,hy,hrep⟩ := h.selectMarks hw
  obtain ⟨I',B',w',L',r',h'⟩ := h.fromRow hy
  obtain ⟨t,⟨y₀,A₀,I₀,B₀,L₀,r₀,h₀,hr⟩,hm⟩ :=
    natMinimum P ⟨w',y,_,I',B',L',r',h',hrep⟩
  refine ⟨y₀,A₀,I₀,B₀,t,L₀,r₀,h₀,?_⟩
  by_cases ht : t=1
  · exact .inl ht
  exact .inr ⟨h₀,by have := h₀.limits;omega,hr,
    fun hh he => hm _ ⟨_,_,_,_,_,_,hh,he⟩⟩
end Roof

end
end MixedForest
