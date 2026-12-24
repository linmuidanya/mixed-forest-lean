import MixedForest.CountRows

/-! # Charging a ban once across the two disjoint incidence boards -/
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

def Trimmed (G H : Graph n) (ν : Nat) :=
  subgraph H G ∧ (∀ (S : VSet n) (i : Fin n),card (into G S i)≤card (into H S i)+ν) ∧ ∀ T,subgraph T G → size T≤size (fun e => T e ∧ H e)+ν

theorem wholeTrim (G : Graph n) : Trimmed G G 0 :=
  ⟨fun _ h => h,fun _ _ => Nat.le_refl _,fun _ ht => monoSize (fun _ h => ⟨h,ht _ h⟩)⟩

theorem colorTrim (hr : rainbow c G) (a : Nat) :
    Trimmed G (EvenForest.discard c G [a]) 1 := by
  refine ⟨fun _ h => h.1,fun S => (afterSingleColor hr (a:=a) (R:=EvenForest.discard c G [a]) (fun _ h => h) S S).2,?_⟩
  intro T ht
  have hu := discardLoss (rainbowSub hr ht) (allV n) [a]
  rw [countAllEdges,countAllEdges,List.length_singleton] at hu
  exact Nat.le_trans hu (Nat.add_le_add_right
    (monoSize (fun e h => ⟨h.1,ht _ h.1,h.2⟩)) 1)

theorem trimContacts (hr : Trimmed G H ν)
    (hW : apart W S) (ha : inside U S) (hb : inside V S) :
    contacts G W S+contacts G U V≤contacts H W S+contacts H U V+ν := by
  let T (Z : Graph n) : Graph n := fun e => bipart Z W S e ∨ bipart Z U V e
  have hh (Z : Graph n) : size (T Z)=contacts Z W S+contacts Z U V := by
    refine splitSize _ _ _ (fun _ => Iff.rfl) ?_
    rintro e ⟨_,h⟩ ⟨_,h'⟩
    have h₁ : S e.val.1 ∧ S e.val.2 :=
      h'.elim (fun h => ⟨ha _ h.1,hb _ h.2⟩) (fun h => ⟨hb _ h.1,ha _ h.2⟩)
    exact h.elim (fun h => hW _ h.1 h₁.1) (fun h => hW _ h.2 h₁.2)
  rw [←hh,←hh]
  apply Nat.le_trans (hr.2.2 (T G) (fun e h => h.elim And.left And.left))
  apply Nat.add_le_add_right
  apply monoSize
  rintro e ⟨h,h'⟩
  exact h.elim (fun h => Or.inl ⟨h',h.2⟩) (fun h => Or.inr ⟨h',h.2⟩)

theorem trimDegree (hr : Trimmed G H ν) (S : VSet n) (i : Fin n) :
    card (into G S i)≤card (into H S i)+ν := hr.2.1 S i

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem centralLoss (hl : subgraph H G)
    (hi : middleRows I B i) :
    card (into H (diffV (verts C) I) i) ≤
      card (into H A i)+card (into H (depths C A I B) i) := by
  have ha : inside A (diffV (verts C) I) :=
    fun j h => ⟨sp.cost.inA _ h,sp.cost.leftGap j h⟩
  rw [intoSplit H i ha]
  apply Nat.add_le_add_left;apply cardMono
  rintro j ⟨⟨⟨hj,hj'⟩,h⟩,he⟩
  have hb : ¬B j := by
    intro hb;apply sp.cost.other i j hi.2 hb
    obtain ⟨e,he,hh⟩ := he
    exact ⟨e,he,hl _ hh⟩
  exact ⟨⟨hj,fun h' => h'.elim h (fun h' => h'.elim hj' hb)⟩,he⟩

theorem regularBillOf (hl : subgraph H G) (hy : inside Y₀ (middleRows I B))
    (hs : ∀i,Y₀ i → card (into H (diffV (verts C) I) i)+k≤p) :
    contacts H (middleRows I B) (diffV (verts C) I)+k*card Y₀≤card (middleRows I B)*p := by
  have ha : apart (middleRows I B) (diffV (verts C) I) := fun _ h h' => h'.2 h.1
  have hb := contactsMax (G:=H) (k:=p-k)
    (show apart Y₀ (diffV (verts C) I) from fun i h => ha _ (hy _ h))
    (fun i h => by have := hs _ h;omega)
  have hc : contacts H (diffV (middleRows I B) Y₀) (diffV (verts C) I) ≤
      card (diffV (middleRows I B) Y₀)*p :=
    Nat.le_trans (monoSize (fun _ he => ⟨hl _ he.1,he.2⟩))
      (sp.cost.middlePrice (fun _ h => h.1))
  rw [contacts_split H hy ha]
  rw [←cardSubtract hy,Nat.add_mul]
  by_cases hk : k≤p
  · have := Nat.add_le_add_right hb (k*card Y₀)
    rw [←Nat.add_mul,Nat.sub_add_cancel hk,Nat.mul_comm p] at this
    omega
  have he : card Y₀=0 := by
    apply Nat.eq_zero_of_not_pos;intro h;obtain ⟨i,hi⟩ := cardPos h
    have := hs i hi;omega
  rw [he,Nat.zero_mul,Nat.mul_zero];rw [he,Nat.mul_zero] at hb;omega

end Spine


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem singleBill (hp : 1≤p) (ht : Trimmed G H ν)
    (he : 2*(partCost R S + countIn G W + contacts H W (verts C)) + k ≤
      2*p*(n-C.length)+2*δ)
    (hr : contacts H (middleRows I B) (diffV (verts C) I)+m≤card (middleRows I B)*p) :
    k+2*m ≤ 2*(circleAllowance n q b η C.length p w+ν+δ) := by
  have ha := h.lengths
  have hb := h.reservePrice hp
  have hc := h.trace.cost.retainedBill (κ:=C.length-2*p) h.trace.breaks (by omega) hp
  have hd := trimContacts ht h.separation
    (show inside (middleRows I B) (verts C) from fun i hi => h.trace.cost.inI i hi.1)
    (show inside (diffV (verts C) I) (verts C) from fun _ h => h.1)
  have := h.price.2
  unfold regularBill at hc
  unfold circleAllowance comparisonRoom
  rw [Nat.mul_assoc] at he
  omega
end Scene

end
end MixedForest
