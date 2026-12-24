import MixedForest.ShortRangeA
import MixedForest.ShortRangeB
import MixedForest.ShortRangeC
import MixedForest.ShortRangeD
import MixedForest.ShortRangeE
import MixedForest.ActualRooms

/-! # Reduction to two adjacent contact counts in the last small budgets -/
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

theorem smallBands (hq : 2≤q) (ht : q≤6) : cycleTest q=true := by
  have hh : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact checkedShort2
  · exact checkedShort3
  · exact checkedShort4
  · exact checkedShort5
  · exact checkedShort6

structure LastScene (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (R : Graph n) (S W : VSet n)
    (x : Fin n) (f : Fin n → Fin n) (p d : Nat)
    (A I B : VSet n) (w : Nat) (L : VSet n) (r : Nat) : Prop extends
    Scene c F q b η 𝒯 G C R S W x f p d A I B w L r where
  multiple : 2≤q
  evens : evenCount F≤2
  few : q≤3
  little : b≤13
  large : b≤p
  narrow : p≤b+1

theorem Scene.last (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
    (he : evenCount F≤2) (hq : 2≤q) (hu : q≤6) :
    LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r := by
  rcases h.remaining he hq hu (smallBands hq hu) with ha|⟨ha,hb,hh,hi,_⟩
  · exact (h.rotation ha).elim
  exact ⟨h,hq,he,ha,hb,hh,hi⟩

theorem noPairFromFour (h : IsMixed F) (h₂ : 2∉F) (hl : 4≤longer F)
    (hn : F.sum≤n) : antiRamsey n F=mixedValue n F := by
  by_cases h₀ : 7≤longer F
  · exact noPairMany h h₂ h₀ hn
  apply noPairReduced h h₂ _ hn
  intro u J c b η 𝒯 G C he hw
  obtain ⟨P,R,S,W,x,f,p,d,hP⟩ := hw.arrange
  obtain ⟨A,I,B,w,L,r,hs⟩ := hP.selectCut
  have := (hs.last he (by omega) (by omega)).few
  omega

def LastExclusion : Prop :=
  ∀ {n F q b η} {c : Coloring n} {𝒯 G C R S W x f p d A I B w L r},
    LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r → False

theorem classification_iff_last : MixedClassification ↔ LastExclusion := by
  rw [classification_iff_small_window]
  constructor
  · intro hs n F q b η c 𝒯 G C R S W x f p d A I B w L r h
    exact hs h.multiple (Nat.le_trans h.few (by decide)) h.evens h.toShortWindow
  intro hs n F q b η c 𝒯 G C hq ht he h
  obtain ⟨P,R,S,W,x,f,p,d,hP⟩ := h.arrange
  obtain ⟨A,I,B,w,L,r,h'⟩ := hP.selectCut
  exact hs (h'.last he hq ht)

end
end MixedForest
