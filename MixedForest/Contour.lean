import MixedForest.RowPay

/-! # Full accounting at a maximum-contact cycle -/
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

def away (R : Graph n) (C : WalkList n) :=
  partCost R (verts C)

structure Contour (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (R : Graph n) (S W : VSet n)
    (x : Fin n) (f : Fin n → Fin n) (p d : Nat) : Prop extends
    ShortWindow c F q b η 𝒯 G C where
  main : S∈𝒯
  onMain : inside (verts C) S
  extra : W=diffV S (verts C)
  lift : Reach c G R S d
  height : C.length+d+2=F.sum
  peak : Peak G (allV n) C x
  least : ∀ Q y,longestCycle G (allV n) Q → Peak G (allV n) Q y →
    countIn G (verts C)≤countIn G (verts Q)
  orbit : Orbit G (allV n) C f
  count : p=card (into G (verts C) x)

theorem ShortWindow.arrange (h : ShortWindow c F q b η 𝒯 G C) :
    ∃ P R S W x f p d,Contour c F q b η 𝒯 G P R S W x f p d := by
  have hs := h.params
  have hh := h.upper
  obtain ⟨P,x,hP,hx,hmin⟩ := getPeak h.best (by rw [cardAll];omega)
  have hp : P.length=C.length := Nat.le_antisymm (h.best.2 _ hP.1) (hP.2 _ h.best.1)
  have ht : ShortWindow c F q b η 𝒯 G P := ⟨h.toNoPairCase,h.repr,h.tight,hP,
    hp ▸ h.lower,by omega⟩
  have hd : P.length+(F.sum-P.length-2)+2=F.sum := by omega
  obtain ⟨S,R,hM,hi,hr⟩ := ht.partRep hd
  obtain ⟨f,hf⟩ := oriented hP
  exact ⟨P,R,S,_,x,f,_,_,ht,hM,hi,rfl,hr,hd,hx,hmin,hf,rfl⟩

namespace Contour
variable (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
include a₀

theorem lengths :
    1≤d ∧ d≤q ∧ card (verts C)=C.length ∧ 4≤C.length ∧
    C.length+d=2*b+q+2 ∧ C.length+card W+card (outside S)=n ∧ 2*p≤C.length := by
  have ht := a₀.params
  have h := a₀.lower;have := a₀.upper;have := a₀.height
  have hc := cardList a₀.best.1.2.1
  have he := cardOutside S
  have hm := cardSubtract a₀.onMain;rw [←a₀.extra] at hm
  have hp := a₀.orbit.separated (A:=into G (verts C) x) (fun _ h => h.1)
    (fun _ h hx => a₀.orbit.banNext (by omega) a₀.peak.1 a₀.peak.2.1 h hx.2)
  rw [←a₀.count] at hp
  omega

theorem separation : apart W (verts C) :=
  a₀.extra.symm ▸ (fun _ h => h.2)

theorem price :
    UsesColors c=countIn G (verts C)+away R C ∧
    away R C=partCost R S+countIn G W+contacts G W (verts C) := by
  have h₁ : UsesColors c=countIn G (verts C)+away R C := by
    rw [←repSize a₀.lift.full,contactsAll R (verts C),a₀.lift.insideCount a₀.onMain]
    unfold away partCost;omega
  have h₂ := a₀.lift.account
  rw [splitRect G a₀.onMain,←a₀.extra,contacts_comm] at h₂
  exact ⟨h₁,by omega⟩

theorem band : TailBand G (verts C) W d := by
  rw [a₀.extra]
  exact a₀.toShortWindow.band a₀.lift.joined a₀.onMain a₀.height

theorem top (hy : W y) : card (into G (verts C) y)≤p := by
  rw [a₀.count]
  exact a₀.peak.2.2 _ a₀.best _ trivial (a₀.separation _ hy)

theorem chosen (hp : 1≤p) : W x := by
  rw [a₀.extra]
  refine ⟨activeInside a₀.repr a₀.main a₀.onMain _ ⟨a₀.peak.2.1,?_⟩,a₀.peak.2.1⟩
  rw [a₀.count] at hp
  obtain ⟨y,hy,he⟩ := cardPos hp
  exact ⟨y,hy,he⟩


theorem priceBound (hδ : δ=0 ∨ sparseRich G (verts C) W)
    (hb : 4*p≤k) (he : 2*(d+1)≤k) (hl : 2≤d → C.length+2*(d+1)≤k)
    (hp : 4*p+2≤k ∨ 4*C.length+6≤3*k ∨ 3*p>C.length ∨
      (0<δ ∧ C.length+2≤k)) :
    4*away R C≤k*(n-C.length)+4*δ := by
  have ht := a₀.lengths
  have hh : Rates G (verts C) W (fun i => 4*card (into G (verts C) i)) d k 4 δ := by
    refine ⟨hδ,?_,?_,?_,?_,?_⟩
    · intro h;apply a₀.toShortWindow.shallow;have := a₀.height;omega
    · intro y hy;have := a₀.top hy;omega
    · intro hd y hy hn
      have hz : card (into G (verts C) y)=0 := by
        apply Nat.eq_zero_of_not_pos
        intro hv
        obtain ⟨i,hi,ha⟩ := cardPos hv
        exact hn ⟨i,hi,ha⟩
      omega
    · intro hd y hy hn
      have := hl hd
      unfold highRow at hn
      omega
    intro i j hi hj hij _ hk
    have := a₀.top hi;have := a₀.top hj
    have := a₀.band.pair i j hi hj hij
    unfold highRow at hk
    rcases hp with hp|hp|hp|hp
    · omega
    · omega
    · omega
    omega
  have hs := hh.sum a₀.band ht.1 ((contactTally G a₀.separation).mul 4)
  have he' := Nat.mul_le_mul_right (card (outside S)) he
  rw [Nat.mul_assoc] at he'
  have hv := a₀.lift.external
  rw [a₀.price.2,show n-C.length=card W+card (outside S) by omega,Nat.mul_add k]
  omega


theorem rough :
    4*away R C ≤ (4*max p 1+(if d=1 then 2 else 2*(d+1)))*(n-C.length) := by
  have := a₀.lengths
  by_cases hd : d=1
  · rw [ite_eq_left hd]
    exact a₀.priceBound (δ:=0) (.inl rfl) (by omega) (by omega)
      (by omega) (.inl (by omega))
  -- For a small contact maximum, bound every light row by p as well.
  have ht : 2≤d := by omega
  let k := 4*max p 1 + 2*(d+1)
  have hh : Rates G (verts C) W (fun i => 4*card (into G (verts C) i)) d k 4 0 := by
    refine ⟨.inl rfl,(by omega),?_,(by omega),?_,?_⟩
    · intro i hi;have := a₀.top hi;unfold k;omega
    · intro _ i hi _;have := a₀.top hi;unfold k;omega
    intro i j hi hj _ _ _
    have := a₀.top hi;have := a₀.top hj;unfold k;omega
  have hs := hh.sum a₀.band (by omega) ((contactTally G a₀.separation).mul 4)
  have he' := Nat.mul_le_mul_right (card (outside S)) (show 2*(d+1)≤k by unfold k;omega)
  rw [Nat.mul_assoc] at he'
  have hv := a₀.lift.external
  rw [a₀.price.2,show n-C.length=card W+card (outside S) by omega,ite_eq_right hd]
  change _≤k*(card W+card (outside S))
  rw [Nat.mul_add k]
  omega

theorem middle :
    4*away R C ≤ max (C.length+2*(d+1)) (4*p+2)*(n-C.length) :=
  a₀.priceBound (δ:=0) (.inl rfl) (by omega) (by omega)
    (by omega) (.inl (by omega))

theorem sharp (hp : C.length+2*(d+1)<4*p) (hp' : C.length<3*p) :
    away R C ≤ p*(n-C.length) := by
  have := a₀.priceBound (δ:=0) (k:=4*p) (.inl rfl) (by omega) (by omega)
    (by omega) (.inr (.inr (.inl hp')))
  rw [Nat.mul_assoc 4 p] at this;omega

end Contour

end
end MixedForest
