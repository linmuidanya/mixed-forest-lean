import MixedForest.HostScale

/-! # Pricing omitted hubs and deep contacts without rounding the crossover -/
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

variable {α β γ P₁ limit unit shift i₁ i₂ a₁ a₂ m₁ m₂ r₁ r₂ : Nat}

variable {fee loss slice width alloc j₀ margin W₀ center added : Nat}

def directCore (den M a v w : Nat) :=
  a*M-chooseTwo (a+1)*den+
    den*(w*min w v+(w+min w v)*(v-w)+chooseTwo (v-w))+
    (M-den*(a+v+w+1))*min (v-w) (v/2)

def coarseCore (den M a v : Nat) := 4*(2*a+v)*M+v*v*den
def broadCap (q b η d s : Nat) :=
  coarseCore (2*b) (crossRows q b η) 0 s +
    4*(d+5)*(rimWidth q b η+2*b*d)

theorem quadGap (h : w≤k) : 4*w*(k-w)≤k*k := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  rcases Nat.le_total w z with hh|hh
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hh;grind
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hh;grind

theorem deepWide (hb : 8*w≤4*m+k) (hm : k+w+1≤m) :
    8*deepAllowance k w m ≤ 4*k*m+k*k := by
  unfold deepAllowance
  by_cases hw : w≤k
  · rw [Nat.min_eq_left hw]
    have := quadGap hw
    have := twiceChoose (k-w)
    have := Nat.mul_le_mul_left (m-k-w-1) (show 2*min (k-w) (k/2)≤k by omega)
    have := congrArg (k*·) (show m-k-w-1+k+w+1=m by omega)
    have := congrArg (fun x => x*x) (Nat.sub_add_cancel hw)
    have := congrArg (w*·) (Nat.sub_add_cancel hw)
    grind
  rw [Nat.min_eq_right (by omega),Nat.sub_eq_zero_of_le (show k≤w by omega),
    show chooseTwo 0=0 from rfl,Nat.min_eq_left (by omega : 0≤k/2)]
  have := Nat.mul_le_mul_right k hb
  grind

theorem deepMoving {M a v den : Nat}
    (hs : a+v+w+1≤m) (hw : den*m ≤ M+added) (he : 2*a+v≤2*q) :
    den*(a*m-chooseTwo (a+1)+deepAllowance v w (m-a)) ≤
      directCore den M a v w+q*added := by
  let z := min (v-w) (v/2)
  have h₁ : den*(m-a-v-w-1)≤(M-den*(a+v+w+1))+added := by
    have hv := congrArg (den*·) (show m-a-v-w-1+(a+v+w+1)=m by omega)
    rw [Nat.mul_add] at hv;omega
  have h₂ : den*(a*m-chooseTwo (a+1))≤(a*M-chooseTwo (a+1)*den)+a*added := by
    have := Nat.mul_le_mul_left a hw
    rw [Nat.mul_sub]
    rw [Nat.mul_comm den (chooseTwo (a+1)),←Nat.mul_assoc,Nat.mul_comm den a,Nat.mul_assoc]
    rw [Nat.mul_add] at this;omega
  have := Nat.mul_le_mul_right z h₁
  have := Nat.mul_le_mul_right added (show a+z≤q by unfold z;omega)
  unfold deepAllowance directCore z at *
  grind



variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem space :
    2*(p-b)+(ℓ-p-b-(p-b)) ≤ 2*q ∧
    8*w≤4*(n-b-(p-b))+(ℓ-p-b-(p-b)) ∧
    p-b+(ℓ-p-b-(p-b))+w+1≤n-b ∧
    p-b+(ℓ-p-b-(p-b))=ℓ-p-b ∧
    2*(p-b)+(ℓ-p-b-(p-b))=q+2-d+(b-p) := by
  have := h.many;have := h.long;have := h.fits;have := h.cycle;have := h.depth
  have := h.width;have := h.gaps;have := h.span;have := h.norm
  omega

theorem raw :
    2*(2*b)*Ω ≤ (d+5)*(rimWidth q b η+2*b*d) := by
  have := Nat.mul_le_mul_left (2*b) h.charge
  have := Nat.mul_le_mul_left (d+5) h.ceiling
  grind

theorem coarsened :
    8*scaledCost n q b η E ≤
      coarseCore (2*b) (crossRows q b η) (p-b) (ℓ-p-b-(p-b)) +
        4*(d+5)*(rimWidth q b η+2*b*d) := by
  let a:=p-b
  let v:=ℓ-p-b-(p-b)
  have ht := h.space
  have hb := deepWide ht.2.1 (by omega)
  have hs := h.second
  simp only [coreTerms] at hs
  have he : 8*E≤4*(2*a+v)*(n-b)+v*v+8*Ω := by
    have := Nat.mul_le_mul_left v (show n-b-(p-b)≤n-b by omega)
    have := Nat.sub_le ((p-b)*(n-b)) (chooseTwo (p-b+1))
    unfold v a at *
    grind
  have hi := h.realRow
  have hw : 2*b*(n-b)≤crossRows q b η+above n q b η := by omega
  have h₁ := Nat.mul_le_mul_left (4*(2*a+v)) hw
  have h₂ := Nat.mul_le_mul_left (2*b) he
  have h₃ := Nat.mul_le_mul_right (above n q b η) ht.1
  have := h.raw;have := h.realCost
  unfold coarseCore a v at *;grind

theorem fine :
    scaledCost n q b η E ≤
      directCore (2*b) (crossRows q b η) (p-b) (ℓ-p-b-(p-b)) w+2*b*Ω := by
  have hs:=h.space
  have hm:=h.realRow
  have hh := deepMoving (m:=n-b) (a:=p-b) (v:=ℓ-p-b-(p-b)) (w:=w) (q:=q)
    (den:=2*b) (M:=crossRows q b η) (added:=above n q b η)
    hs.2.2.1 (by omega) hs.1
  have he := h.second
  simp only [coreTerms] at he
  have := Nat.mul_le_mul_left (2*b) he;have := h.realCost;grind

theorem broad (hs : q+2-d+(b-p)≤s) :
    8*scaledCost n q b η E ≤ broadCap q b η d s := by
  have hl:=h.space.2.2.2.2
  have := Nat.mul_le_mul_left (crossRows q b η)
    (show 2*(p-b)+(ℓ-p-b-(p-b))≤s by omega)
  have hv : ℓ-p-b-(p-b)≤s := by omega
  have := Nat.mul_le_mul_right (2*b) (Nat.mul_le_mul hv hv)
  have := h.coarsened
  unfold broadCap coarseCore at *
  grind
end Strip

end
end MixedForest
