import MixedForest.PruneRows

/-! # Integer budgets before and after the four initial vertices -/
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

def advance (n q b η : Nat) :=
  chooseTwo (2*b+q+2)-(splitValue n b+η)

theorem NoPairCase.cuts (h : NoPairCase c F q b η) (hr : rep c G)
    (hc : card A=b) :
    missing G A + holes G A (outside A)+advance n q b η+2+η≤countIn G (outside A) := by
  have hh := contactsAll G A
  rw [contacts_comm] at hh
  have hf := holesTotal G (A:=A) (B:=outside A) (fun _ h h' => h' h)
  have he := missingEq G A
  have hc' := cardOutside A
  have hl := congrArg (b*·) hc'
  have hs := splitExact (show b≤n by omega)
  have ht := twiceChoose b
  have hk := twiceChoose (b+1)
  have hp := h.palette
  have hsz := repSize hr
  have hD : splitValue n b+advance n q b η+2+η≤size G := by
    unfold advance;omega
  rw [hc] at hf he hl
  have : chooseTwo b + b*card (outside A)=splitValue n b := by grind
  omega

/-- The credit is measured in edges. Only the actual integer rows are matched. -/
structure BridgeScale (q b η m ξ : Nat) : Prop where
  many : 7≤q
  budget : 2*q≤b
  flag : η=1 ∨ η=0 ∧ 2*q+2≤b
  actual : b+q≤m
  lower : b*(21*q+1)+(1-η) ≤ 4*(b*m+ξ)
  extra : b*(b+3*q) ≤ b*m+ξ+b
  upper : m+4 ≤ 3*(b+η-1)
  ceiling : b*m+ξ+4*b≤3*b*(b+η-1)

theorem dockOuter (hq : 7≤q) (hb : 2*q≤b) (hη : η=1 ∨ η=0 ∧ 2*q+2≤b) :
    4*q*b+q*q+3*q+2+15*b ≤ 3*b*b+6*η*b+2*η := by
  rcases hη with hη|⟨hη,hb'⟩
  · subst η
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  subst η
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
  grind

theorem dockInner (hq : 7≤q) (hb : 2*q≤b) (hη : η≤1) :
    b*(21*q+1)+(1-η)+2*b+4*η ≤ 2*(3*b*b+4*q*b+q*q+3*q+2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
  grind

theorem NoPairCase.scale (h : NoPairCase c F q b η) (hq : 7≤q) :
    BridgeScale q b η (n-b-4) (advance n q b η) := by
  obtain ⟨_,hb,hη,hs,hn⟩ := h.params
  have hth := h.palette.2.2
  have ht := splitStep (show b<n by omega)
  have hr := splitExact (show b≤n by omega)
  have hK := twiceChoose (2*b+q+2)
  have hB := twiceChoose (b+1)
  have hm := congrArg (b*·) (show n=n-b-4+b+4 by omega)
  let M := n-b-4
  let X := advance n q b η
  have hL : 3*b*b+4*q*b+q*q+3*q+2≤2*(b*M+X)+b+2*η := by
    have : chooseTwo (2*b+q+2)≤splitValue n b+η+X := by unfold X advance;omega
    unfold M;grind
  have hU : 2*(b*M+X)+2*η≤3*b*b+4*q*b+q*q+3*q+2+b := by
    have : splitValue n b+η+X≤chooseTwo (2*b+q+2)+b := by unfold X advance;omega
    unfold M;grind
  have hC : 2*(b*M+X)+8*b≤6*b*(b+η-1) := by
    have := dockOuter hq hb hη
    have := congrArg (b*·) (show b+η-1+1=b+η by omega)
    grind
  refine ⟨hq,hb,hη,by omega,?_,?_,?_,?_⟩
  · change b*(21*q+1)+(1-η)≤4*(b*M+X)
    have := dockInner hq hb (show η≤1 by omega)
    omega
  · change b*(b+3*q)≤b*M+X+b
    have := Nat.mul_le_mul_right b hb
    grind
  · change M+4≤3*(b+η-1)
    apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
    grind
  change b*M+X+4*b≤3*b*(b+η-1)
  grind


theorem BridgeScale.proportional (h : BridgeScale q b η m ξ) (ha : 1≤a) (hb : a≤b) :
    a*(21*q+1)+(1-η) ≤ 4*(a*m+ξ) := by
  have hp := h.lower
  have hq := h.many
  have := Nat.mul_le_mul_left a hp
  have := Nat.mul_le_mul_right ξ hb
  have hh := Nat.mul_le_mul_right (1-η) ha
  by_cases he : η=1
  · subst η
    apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
    grind
  have hx := h.flag.resolve_left he
  have : a*(21*q+1)<4*(a*m+ξ) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    have := Nat.mul_le_mul_right b (show 1≤1-η by omega)
    grind
  omega

def slotPrice (j ℓ : Nat) := max ((j+1)/2) (j-ℓ)

/-- Both comparisons use the same set of b labels. M is the number of
actual rows after four vertices are spent. The second option for a large
family charges its required singleton. -/
structure OuterGates (q b η m ξ E p : Nat) : Prop where
  degree : 3*E≤(4*q+2)*p
  upperE : b*E ≤ b*(q*(m-min (2*q) (b-q)+1)+1)+q*ξ
  tail : ∀ j, b-q<2*q → 2*q≤j → j≤b+q →
    b*E ≤ b*(slotPrice j (b-q)*(m-j+1)+1+η)+slotPrice j (b-q)*ξ ∨
    (4*q+2)*(j+3)<3*(slotPrice j (b-q)*(m-j+1)+ξ+2+η)

structure HighRows (q b η m ξ E p D : Nat) : Prop extends
    BridgeScale q b η m ξ, OuterGates q b η m ξ E p where
  large : 8*q+5<E
  price : D+ξ+2+η≤E


namespace HighRows
variable (h : HighRows q b η m ξ E p D)
include h

theorem reserve : 7≤p := by
  have := h.large
  have := h.degree
  have := h.many
  by_cases he : p≤6
  · have := Nat.mul_le_mul_left (4*q+2) he
    grind
  omega

theorem anchor (hl : ℓ=min (2*q) (b-q)) :
    b*D+b*ξ < b*(q*(m-ℓ+1))+q*ξ := by
  have hh := h.upperE
  rw [←hl] at hh
  have := Nat.mul_le_mul_left b h.price
  have h₀ := h.budget
  have hq := h.many
  grind

theorem links (hl : ℓ=min (2*q) (b-q)) : D<q*(m-ℓ+1) := by
  have := h.anchor hl
  have := Nat.mul_le_mul_right ξ (show q≤b by have := h.budget;omega)
  exact Nat.lt_of_mul_lt_mul_left (a:=b) (by omega)

theorem inner (hl : ℓ=min (2*q) (b-q))
    (hr : r=min (p-4) ((m-ℓ+1)/2)) : D<m+(2*q-2)*r := by
  have hq := h.many
  have hb := h.budget
  have hm := h.actual
  have hp := h.reserve
  by_cases he : r=(m-ℓ+1)/2
  · have hh := h.links hl
    have h₁ := Nat.mul_le_mul_left (q-1) (show m-ℓ+1≤2*r+1 by omega)
    have := congrArg (·*r) (show 2*(q-1)=2*q-2 by omega)
    have := congrArg (·*(m-ℓ+1)) (show q-1+1=q by omega)
    grind
  have hf := h.toBridgeScale.proportional (show 1≤1 by omega) (by omega)
  have ht := h.degree
  have hv := h.price
  have hx := Nat.mul_le_mul_right (p-7) (show 8≤2*q by omega)
  have := congrArg (2*q*·) (show p-7+7=p by omega)
  have := congrArg (·*r) (show 2*q-2+2=2*q by omega)
  have := congrArg (2*q*·) (show r+4=p by omega)
  grind
end HighRows

end
end MixedForest
