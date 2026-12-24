import MixedForest.MoreMiddles

/-! # Keeping both the prescribed entrance and the matching after one ban -/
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

def AtHubs (G H : Graph n) (A : VSet n) : Prop :=
  ∀ {i y},A i → adj G i y → adj H i y

theorem AtHubs.size (h : AtHubs G H A) (i) (hi : A i) (V : VSet n) :
    card (into G V i)≤card (into H V i) :=
  cardMono (fun _ h' => ⟨h'.1,h hi h'.2⟩)

theorem AtHubs.partners (h : AtHubs G H A)
    (hh : TwoPartners G A V) : TwoPartners H A V := by
  intro i hi j hj
  obtain ⟨u,hu,z,hv,hv'⟩ := hh i hi j hj
  exact ⟨u,hu,z,⟨hv.1,h hi hv.2⟩,hv'.1,h hu.1.1 hv'.2⟩

theorem AtHubs.room (h : AtHubs G H A) (hh : Roomy G A V m k) :
    Roomy H A V m k := by
  intro j hj hj' T ht
  obtain ⟨y,hy,ht,he⟩ := hh j hj hj' T ht
  have hl : inside (into G A y) (into H A y) :=
    fun _ hi => ⟨hi.1,adjSym (h hi.1 (adjSym hi.2))⟩
  exact ⟨y,hy,ht,Nat.lt_of_lt_of_le he (Nat.add_le_add_right (cardMono hl) _)⟩

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem clearPartner (hr : rainbow c G) (a : Nat) :
    TwoPartners (EvenForest.discard c G [a]) A (regularPool C I B) := by
  let H := EvenForest.discard c G [a]
  have hm := h.trace.cost.marks
  have hh := h.limits
  intro i hi j _
  by_cases he : adj H i x
  · have ht := cardMono (show inside A (into G A x) from fun _ hi => ⟨hi,adjSym (h.trace.toWitness hi)⟩)
    have := trimDegree (colorTrim hr a) A x
    exact mateBySize (.inl h.trace.out) he (show 3≤card (into H A x) by unfold H;omega) j
  obtain ⟨y,hy,hn⟩ := cardPos (show 0<card (without (into G (wholeRows G C W b) i) x) by
    have := h.repeatable i hi;have := cardMinAfter (into G (wholeRows G C W b) i) x;omega)
  let T : VSet n := fun z => z≠x
  have ha : inside A T := fun _ hi e => h.trace.out (e ▸ h.trace.cost.inA _ hi)
  have hv (u) (hu : A u) (he' : adj G u y) : adj H u y :=
    afterBanElse hr (S:=T) (fun h => h rfl) (ha _ hu) hn he' (h.trace.toWitness hi) he
  have ht : inside (within A (into G (verts C) y)) (into H A y) :=
    fun _ hi => ⟨hi.1,adjSym (hv _ hi.1 (adjSym hi.2.2))⟩
  have := within_split A (into G (verts C) y)
  have := h.oneChange hy.1
  have := cardMono ht
  exact mateBySize (.inl (h.separation _ hy.1.1)) (hv _ hi hy.2)
    (show 3≤card (into H A y) by unfold H at *;omega) j

theorem changedFour (hr : rep c H) (ha : AtHubs (EvenForest.discard c G [a]) H A)
    (hs : Starts H A (gapRows C A I B) (allV n) 1) : False := by
  have hg := rainbowSub h.lift.full.1 h.lift.lift
  have ht := colorTrim hg a
  have hb : 1≤roofBan η w := by
    have := h.twice;have := h.soleCase;unfold roofBan;split <;> omega
  refine h.singleLaunch hr hs ?_ (ha.partners (h.clearPartner hg a)) (ha.room (h.roomy ht hb))
  intro i hi
  have := h.threeBefore i hi
  have := trimDegree ht (regularPool C I B) i
  have := ha.size i hi (regularPool C I B);omega
end ChoiceRoof

end
end MixedForest
