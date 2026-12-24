import MixedForest.ProtectedStart

/-! # A low-count test without a lower bound of seven on the odd count -/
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

def residualNeed (η k : Nat) := 1+η+3*k+chooseTwo k

def guardLoss (b m k : Nat) := max ((b-2)*k) (m-6+(b-3)*k)

/-- D is an upper bound on the deficit, J₀ counts the required color
surplus over the split value and m includes the four vertices to be used. -/
structure Protection (q b η m J₀ D : Nat) : Prop where
  size : b+q+7≤m
  price : D+16≤2*m
  rare : D+5<m+2*(b+η-4)
  safe : ∀ k,(b-2)*k≤D → 5+k≤m ∧ residualNeed η k<J₀+(b-2)*k
  guarded : ∀ k,guardLoss b m k≤D → 8+k≤m ∧ residualNeed η k+15<J₀+guardLoss b m k

open Easy

theorem NoPairCase.protected (h : NoPairCase c F q b η) (hq : 2≤q) (he : evenCount F≤2)
    (hr : rep c G) (ha : card A=b)
    (hs : Protection q b η (n-b) (advance n q b η+2+η) D)
    (hcap : countIn G (outside A)≤D+advance n q b η+2+η) : False := by
  have hm := h.params
  obtain ⟨H,r,hc⟩ := restrictedExists (X:=allV n) G (A:=A)
    (fun _ _ => trivial) (by omega)
  rw [ha] at hc
  have hb := hc.amount
  have hl := hc.best A (fun _ _ => trivial) ha
  have hp := h.cuts hr hb
  have hw : card (outside H)=n-b := by have := cardOutside H;omega
  have hv := hs.size;have hd := hs.price;have hrare := hs.rare
  obtain ⟨i,hi⟩ := cardPos (S:=H) (by omega)
  obtain ⟨z,⟨i,hi,hi'⟩,hz⟩ := natMinimum
    (fun z => ∃ i,H i ∧ card (into G (outside H) i)=z) ⟨_,i,hi,rfl⟩
  have h₀ := hc.three hi hi' (by omega)
  let k:=card (dimRows G H)
  have hu : inside (dimRows G H) (outside H) := diff_in _ _
  have hk : (b-2)*k ≤ holes G H (outside H) := by
    rw [holesFlip]
    apply holesFloor G (fun _ h h' => h h') hu
    intro x hx
    have : ¬3≤card (into G H x) := hx.2
    omega
  have h₁ := holesStep G (show apart H (outside H) from fun x hx h => h hx) hi
  have h₄ (Y) (hY : inside Y (outside H)) (R) (hR : rep c R)
      (hst : Starts R H Y (allV n) η) (hC : Changed G H R)
      (hi₀ : ∀ K,inside K Y → card K=4 → ∀ j,H j →
        2≤card (into R (diffV (outside H) K) j)) : False := by
    have := hC.total
    exact h.lowStarts he hR hb hY hst (by omega) hi₀ (by omega) (by omega)
  by_cases hz' : 7≤z
  · have hh := hs.safe k (by omega)
    obtain ⟨R,hR,hst,hC⟩ := cheaperStarts hr (A:=H) (T:=outside H) (η:=η)
      (fun _ h => h) (by omega) (by change 5+k≤_;omega)
      (by change residualNeed η k<_;omega)
    apply h₄ _ (fun _ h => h) R hR hst hC
    intro K _ hK j hj
    have := hz _ ⟨j,hj,rfl⟩
    have := hC.fromHub _ (fun _ h => h) j hj
    have := intoCut R (outside H) K j
    omega
  have hv' : (b-3)*k≤holes G (without H i) (outside H) := by
    rw [holesFlip]
    apply holesFloor G (fun _ h h' => h h'.1) hu
    intro x hx
    have : ¬3≤card (into G H x) := hx.2
    have := cardMono (show inside (into G (without H i) x) (into G H x)
      from fun _ h => ⟨h.1.1,h.2⟩)
    have := removeOneCard hi
    omega
  have hcost : guardLoss b (n-b) k≤holes G H (outside H) := by
    unfold guardLoss;omega
  have hh := hs.guarded k (by omega)
  obtain ⟨X,hX,h3⟩ := smallerSet (A:=into G (outside H) i) (k:=3) (by omega)
  have hX' : inside X (outside H) := fun _ h => (hX _ h).1
  let T:=diffV (outside H) X
  have ht : inside T (outside H) := diff_in _ _
  have h₃ := cardSubtract hX'
  have ht' := eraseMany (G:=G) (d:=5) hX' (fun y hy => by
    have hh := hc.swapAt hi (show diffV (allV n) H y from ⟨trivial,hX' _ hy⟩)
    rw [ite_eq_left (hX _ hy).2] at hh
    omega)
  obtain ⟨R,hR,hst,hC⟩ := cheaperStarts hr ht (η:=η)
    (by omega) (by change 5+k≤_;unfold T;omega)
    (by change residualNeed η k<countIn G (diffV (outside H) X);omega)
  apply h₄ T ht R hR hst hC
  intro K hK h₅ j hj
  by_cases hji : j=i
  · subst j
    have hxx : into G X i=X := by
      funext y;apply propext;exact ⟨fun h => h.1,fun h => ⟨h,(hX _ h).2⟩⟩
    have hs := hC.fromHub X hX' i hi
    rw [hxx] at hs
    refine Nat.le_trans (show 2≤card (into R X i) by omega) ?_
    exact cardMono (fun y h => ⟨⟨hX' _ h.1,fun h' => (hK _ h').2 h.1⟩,h.2⟩)
  have := holesBound G (show apart (without H i) (outside H) from fun _ h h' => h' h.1)
    (show without H i j from ⟨hj,hji⟩)
  have := hC.fromHub _ (fun _ h => h) j hj
  have := intoCut R (outside H) K j
  omega

end
end MixedForest
