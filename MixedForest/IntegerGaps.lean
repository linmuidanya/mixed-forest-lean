import MixedForest.ManyOdds

/-! # The integer chord bound with both unused parts of the count -/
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


/-- At most one of the exceptional successors can round its degree upwards. -/
def oddRimTax (u w : Nat) := if w=1 then u else (u/2)*w+u%2

def rimFloor (u p w : Nat) := chooseTwo p + p*u + chooseTwo w - oddRimTax u w

def regularBill (G : Graph n) (S I B : VSet n) (p : Nat) :=
  card (middleRows I B)*p-contacts G (middleRows I B) (diffV S I)

namespace EndsCharge
variable (h : EndsCharge G S A I B p)
include h

theorem oddEnds (hw : card (diffV I B)=w) (hc : card S=2*p+κ) :
    contacts G (diffV I B) (diffV S I) ≤ p*w+oddRimTax κ w := by
  have hs : apart (diffV I B) (diffV S I) := fun _ hi hu => hu.2 hi.1
  by_cases hl : 2≤w
  · have hp := pairAverage (G:=G) hs (by omega) (m:=card S) (by
      intro i j hi hj he
      have ha (z) : card (into G (diffV S I) z)≤card (into G S z) :=
        cardMono (fun _ hx => ⟨hx.1.1,hx.2⟩)
      exact Nat.le_trans (Nat.add_le_add (ha i) (ha j)) (h.pair _ _ hi.1 hj.1 he))
    rw [hw,hc,show (2*p+κ)/2=p+κ/2 by omega,Nat.add_mul] at hp
    unfold oddRimTax;rw [ite_eq_right (show w≠1 by omega)];omega
  have hb := contactsBound G hs
  rw [hw,show card (diffV S I)=p+κ by have := cardSubtract h.inI;have := h.left;omega] at hb
  by_cases hz : w=0
  · simp [hz] at hb ⊢;omega
  rw [show w=1 by omega] at hb ⊢
  simpa [oddRimTax] using hb

theorem middlePrice (hi : inside U (middleRows I B)) :
    contacts G U (diffV S I)≤card U*p := by
  have hu : apart U (diffV S I) := fun _ hx ht => ht.2 (hi _ hx).1
  rw [Nat.mul_comm (card U)];apply contactsMax hu
  intro i hx
  exact Nat.le_trans (cardMono (fun _ hv => ⟨hv.1.1,hv.2⟩))
    (h.regular i (hi _ hx).1 (hi _ hx).2)

theorem plainRim (hw : card (diffV I B)=w) (hc : card S=2*p+κ) :
    regularBill G S I B p + missing G (diffV S I) + chooseTwo p + p*κ ≤
      missing G S + oddRimTax κ w := by
  have hi : inside (middleRows I B) I := fun _ h => h.1
  have hj : diffV I (middleRows I B)=diffV I B := by
    funext i;apply propext;unfold middleRows diffV;grind
  have hh := h.middlePrice (fun _ h => h)
  have hl := h.oddEnds hw hc
  have he := cardSubtract hi
  rw [hj,hw,h.left] at he
  have hf := innerHoles G h.inI
  have hg := holesTotal G (cutApart S I)
  have hk := cardSubtract h.inI
  rw [h.left,hc] at hk
  rw [contacts_split G hi (cutApart S I),hj,h.left,
      show card (diffV S I)=p+κ by omega,Nat.mul_add] at hg
  have := missingEq G I
  rw [h.left,h.clean.insideZero] at this
  have h₁ := congrArg (·*p) he
  rw [Nat.add_mul,Nat.mul_comm w p] at h₁
  unfold regularBill
  omega

theorem retainedBill (hw : card (diffV I B)=w) (hc : card S=2*p+κ) (hp : 1≤p) :
    regularBill G S I B p + missing G (diffV S (unionV I B)) +
        holes G (diffV B I) (diffV S (unionV I B)) + rimFloor κ p w ≤ missing G S := by
  have h₁ := h.plainRim hw hc
  have hi : inside (diffV B I) (diffV S I) := fun _ hh => ⟨h.inJ _ hh.1,hh.2⟩
  have h₂ := innerHoles G hi
  rw [show diffV (diffV S I) (diffV B I)=diffV S (unionV I B) by
    funext i;apply propext;unfold diffV unionV;grind] at h₂
  have hg : noCross G (diffV B I) (diffV B I) := fun _ _ hi hj => h.other _ _ hi.1 hj.1
  have h₃ := missingEq G (diffV B I)
  rw [hg.insideZero,←reverseGap (h.left.trans h.right.symm),hw] at h₃
  have hf : oddRimTax κ w ≤ chooseTwo p+p*κ+chooseTwo w := by
    have hh := h.room hw
    have hf := Nat.mul_le_mul_right κ hh.1
    have hx := Nat.mul_le_mul_right κ hp
    rw [Nat.one_mul] at hx
    unfold oddRimTax
    split
    · omega
    have ht := Nat.mul_le_mul_right w (show 2*(κ/2)≤κ by omega)
    rw [Nat.mul_assoc,Nat.mul_comm κ w] at ht
    omega
  unfold rimFloor;omega
end EndsCharge


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp


theorem rimCount (hp : Peak G (allV n) C x) (hp' : 1≤p)
    (hc : C.length=2*p+κ) :
    countIn G (unionV I B)+w*(κ-w)+rimFloor κ p w ≤
      oddRimTax κ w+missing G (verts C) := by
  obtain ⟨P,g,he,sp'⟩ := sp.flipped hp
  have hw := sp'.cost.retainedBill sp'.breaks
    (show card (verts P)=2*p+κ by rw [cardList sp'.turn.best.1.2.1,←he.length_eq,hc]) hp'
  rw [←permSupport he,show unionV B I=unionV I B by funext i;exact propext or_comm] at hw
  have ht : apart (diffV I B) (diffV (verts C) (unionV I B)) :=
    fun _ h h' => h'.2 (.inl h.1)
  have hv := holesTotal G ht
  have hs := cardSubtract (onUnion sp.cost.inI sp.cost.inJ)
  have hx := sp.counts
  rw [hx.1,cardList sp.turn.best.1.2.1] at hs
  rw [sp.breaks,show card (diffV (verts C) (unionV I B))=p+(κ-w) by omega,
      Nat.mul_add,Nat.mul_comm w p] at hv
  have h₁ := sp.cost.oddEnds sp.breaks
    (show card (verts C)=2*p+κ by rw [cardList sp.turn.best.1.2.1,hc])
  have h₂ : apart B (diffV I B) := fun _ hh h => h.2 hh
  have h₃ : apart (diffV I B) (diffV B I) := fun _ hh h => h.2 hh.1
  have hu : unionV I B=unionV B (diffV I B) := by
    funext i;apply propext;unfold unionV diffV;grind
  have hh : noCross G (diffV I B) (diffV I B) := fun _ _ h h' => sp.cost.clean _ _ h.1 h'.1
  have hj : contacts G (diffV I B) B = contacts G (diffV I B) (diffV B I) := by
    apply contacts_subset (fun _ h h' => h.2 h')
    · intro a b ha hb e
      exact ⟨hb,fun h => sp.cost.clean _ _ ha.1 h e⟩
    exact diff_in _ _
  rw [hu,countUnion G h₂,sp.cost.other.insideZero,hh.insideZero,contacts_comm,hj]
  have hδ : diffV (verts C) I=unionV (diffV B I) (diffV (verts C) (unionV I B)) := by
    funext i;apply propext;unfold diffV unionV;have := sp.cost.inJ i;grind
  rw [hδ,splitContacts G (fun _ a b => b.2 (.inr a.1)) (by
    rintro i ha (hb|hb)
    · exact h₃ _ ha hb
    exact ht _ ha hb)] at h₁
  omega
end Spine

end
end MixedForest
