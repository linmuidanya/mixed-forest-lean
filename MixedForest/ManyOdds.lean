import MixedForest.TableA
import MixedForest.TableB
import MixedForest.TableC
import MixedForest.TableD
import MixedForest.NormalizeLong

/-! # An unrestricted number of longer odd paths above the small interval -/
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

set_option maxHeartbeats 2000000 in
theorem certifiedRows (hq : 7≤q) (hu : q<40) : rowVerified q := by
  have hs : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 ∨ q=27 ∨ q=28 ∨ q=29 ∨ q=30 ∨ q=31 ∨ q=32 ∨ q=33 ∨ q=34 ∨ q=35 ∨ q=36 ∨ q=37 ∨ q=38 ∨ q=39 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29
  · exact verified30
  · exact verified31
  · exact verified32
  · exact verified33
  · exact verified34
  · exact verified35
  · exact verified36
  · exact verified37
  · exact verified38
  · exact verified39

theorem ShortWindow.manyImpossible (h : ShortWindow c F q b η 𝒯 G C)
    (he : evenCount F≤2) (hq : 7≤q) : False := by
  obtain ⟨hu,hb⟩ := h.bounded he hq
  obtain ⟨_,_,_,_,_,_,_,_,_,h'⟩ := h.integerStrip he hq
  have ht : gateRange q (2*q) (6*q)=true := certifiedRows hq hu
  exact h'.checkedBetween ht h'.long (by omega)

/-- All hosts, any number of triples, any positive number of even components
of order at least four, and at least seven odd paths of order at least five. -/
theorem noPairMany (h : IsMixed F) (h₂ : 2∉F) (hl : 7≤longer F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  apply noPairReduced h h₂ _ hn
  intro u J c b η 𝒯 G C he hw
  exact hw.manyImpossible he hl

theorem classification_iff_small_window :
    MixedClassification ↔
      ∀ {n F q b η} {c : Coloring n} {𝒯 G C}, 2≤q → q≤6 → evenCount F≤2 →
        ShortWindow c F q b η 𝒯 G C → False := by
  rw [classification_iff_short_window]
  constructor
  · intro h n F q b η c 𝒯 G C hlo _ he a
    exact h hlo he a
  intro h n F q b η c 𝒯 G C hlo he a
  by_cases hu : q≤6
  · exact h hlo hu he a
  exact a.manyImpossible he (by omega)

end
end MixedForest
