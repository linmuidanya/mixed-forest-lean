import MixedForest.PinCount

/-! # Disjoint neighborhoods of surviving terminal classes -/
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


variable {V O D₀ J₀ : VSet n}
variable {R₀ : Pin n → Pin n → Prop} {Dₛ Zₛ : List (Pin n)}

open Pin

structure TipRoom (G : Graph n) (U T S : VSet n) (f : Fin n → Fin n) (q ℓ r : Nat) : Prop where
  sep : apart U S
  terms : card U=2*q
  stub : card T+2*q≤2*ℓ
  parity : card T%2=0
  count : 2≤q
  lo : q≤ℓ
  hi : ℓ≤2*q
  wide : 2*q+ℓ≤card S
  cap : 2*r+ℓ≤card S+1
  available : ∀ x,U x → r≤card (into G S x)
  interior : ∀ j,T j → 2*(card S - card (into G S (f j))) < card S - ℓ+1
  prior : ∀ j,T j → ∀ i,U i → card (into G S i)≤card (into G S (f j))
  price : holes G U S < q*(card S-ℓ+1)
  tight : holes G U S < card S+(2*q-2)*r

theorem rowLimit (ha : apart A Y) (he : ∀ y,Y y → card (into G A y)≤1) :
    contacts G A Y≤card Y := by
  rw [contacts_comm]
  have := contactsMax (G:=G) (show apart Y A from fun i hy hi => ha _ hi hy) he
  omega

theorem intoCut (G : Graph n) (S L : VSet n) (x : Fin n) :
    card (into G S x) ≤ card (into G (diffV S L) x)+card L := by
  have h := cardAfter (into G S x) L
  have hx := cardMono (show inside (diffV (into G S x) L) (into G (diffV S L) x)
    from fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  omega

theorem cardThrough (ha : inside A Y) (hb : inside B Y) (hs : apart A B) :
    card A+card B≤card Y := by
  rw [←sizeDisjoint hs]
  exact cardMono (fun i h => h.elim (ha i) (hb i))


namespace PinCut
variable (h : PinCut G f U T S A Dₛ R₀)
include h

theorem tipsIn : inside A U := fun i hi => (h.repIn i hi).1

theorem liveContacts (ht : TipRoom G U T S f q ℓ r)
    (hx : inside X A) (hy : inside Y (diffV S (sunk S Dₛ)))
    (hc : ∀ x i, X x → into G (diffV S (sunk S Dₛ)) x i → Y i) :
    (r-card (sunk S Dₛ))*card X≤contacts G X Y ∧ contacts G X Y≤card Y := by
  have ha : apart X Y := fun x hg he => ht.sep _ (h.tipsIn _ (hx _ hg)) (hy _ he).1
  constructor
  · apply contactsMin ha
    intro x hg
    have := ht.available x (h.tipsIn x (hx x hg))
    have := intoCut G S (sunk S Dₛ) x
    have := cardMono (show inside (into G (diffV S (sunk S Dₛ)) x) (into G Y x)
      from fun i he => ⟨hc x i hg he,he.2⟩)
    omega
  apply rowLimit ha
  intro i hi
  exact Nat.le_trans (cardMono (show inside (into G X i) (into G A i)
    from fun _ hi => ⟨hx _ hi.1,hi.2⟩)) (h.sparse (hy _ hi))

theorem liveRemainder (ht : TipRoom G U T S f q ℓ r) (hi : living U Dₛ i) :
    card (into G (diffV S (sunk S Dₛ)) i) +
      (r-card (sunk S Dₛ))*(card A-1) ≤ card (diffV S (sunk S Dₛ)) := by
  let W := diffV S (sunk S Dₛ)
  obtain ⟨j,hj,hd⟩ := h.foreign hi
  have hx : inside (without A j) A := fun _ h => h.1
  have hy : inside (diffV W (into G W i)) W := fun _ h => h.1
  have hc := h.liveContacts ht hx hy (by
    intro x y ha he
    exact ⟨he.1,fun h' => ha.2 (hd y h' x ha.1 he.2)⟩)
  have := cardSubtract (show inside (into G W i) W from fun _ h => h.1)
  have hj' := removeOneCard hj
  rw [show card A-1=card (without A j) by omega]
  unfold W at *
  omega

end PinCut

end
end MixedForest
