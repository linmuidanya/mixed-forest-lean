import MixedForest.TipPrices

/-! # The price of a separated stub -/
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


variable {h l a₀ u₀ v₀ e₀ : Nat}

theorem gapProduct {x y z t : Nat} (h : x≤y) (k : z≤t) : x*t+y*z≤x*z+y*t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k
  grind

theorem upperStub (hu : u₀≤2*q) (hq : q≤u₀) (ha : a+1≤u₀) (hl : q≤ℓ)
    (hm : 2*q+ℓ≤m) (he : ℓ+e₀=2*q) (hv : 2*v₀≤m-ℓ+1)
    (hp : u₀*(m+1)+(2*q+a)*v₀+2*e₀*(u₀-a) ≤ D+u₀*u₀+2*u₀*v₀) :
    q*(m-ℓ+1)≤D := by
  have hx := Nat.mul_le_mul_left q (show m-ℓ+1+ℓ≤m+1 by omega)
  by_cases h : 2*u₀≤2*q+a
  · have h₁ := Nat.mul_le_mul_right v₀ h
    have h₂ := gapProduct hq (show u₀+q≤m+1 by omega)
    have h₃ := Nat.mul_le_mul_left q hl
    grind
  have h₁ := gapProduct (show 2*q+a≤2*u₀ by omega) (show 2*v₀+ℓ≤m+1 by omega)
  have h₂ := Nat.mul_le_mul_left a (show ℓ+2*e₀≤m+1 by omega)
  have h₃ := Nat.mul_le_mul_left u₀ (show u₀≤ℓ+e₀ by omega)
  have h₄ := Nat.mul_le_mul_left e₀ (show a≤u₀ by omega)
  have h₅ := congrArg (e₀*·) (show u₀-a+a=u₀ by omega)
  grind

theorem lowerStub (hu : u₀<q) (ha : a+1≤u₀) (hl : 2*l+h+1+2*e₀≤u₀+a)
    (hm : 2*r+ℓ≤m+1) (he : ℓ+e₀=2*q) (hv : (r-l)*(a+1)≤v₀+h)
    (hp : u₀*(m+1)+(2*q+a)*v₀+2*e₀*(u₀-a) ≤ D+u₀*u₀+2*u₀*v₀) :
    m+(2*q-2)*r≤D := by
  have hr : r+1≤v₀+u₀ := by
    by_cases h₀ : r<u₀
    · omega
    have h₁ := Nat.mul_le_mul_right a (show 1≤r-l by omega)
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  have h₁ := gapProduct (show 1≤u₀ by omega) hm
  have h₂ := gapProduct (Nat.le_of_lt hu) hr
  have h₃ := gapProduct (show 1≤u₀ by omega) (show 2*q+1≤u₀+ℓ by omega)
  have h₄ := Nat.mul_le_mul_right r (show 2*q-2+2≤2*q by omega)
  grind

theorem isolatedPrice (hℓ : q≤ℓ) (hm : 2*q+ℓ≤m)
    (hu : u₀≤2*q) (ha : a+1≤u₀) (hh : 2*l+h+1+2*e₀≤u₀+a)
    (he : ℓ+e₀=2*q) (hl : l≤m) (hc : 2*r+ℓ≤m+1)
    (hv : 2*v₀≤m-ℓ+1) (hr : (r-l)*(a+1)≤v₀+h)
    (hp : u₀*(m-l)+(2*q-u₀)*v₀≤D+(u₀-a)*(v₀+h))
    (hd : D<q*(m-ℓ+1)) (hd' : D<m+(2*q-2)*r) : False := by
  have h₁ := stubAggregate hh ha hu hl hp
  have h₂ := stubLoad (show 2*l+1≤u₀+a by omega) ha
  have h : u₀*(m+1)+(2*q+a)*v₀+2*e₀*(u₀-a) ≤ D+u₀*u₀+2*u₀*v₀ := by omega
  by_cases hh' : q≤u₀
  · exact Nat.not_le_of_gt hd (upperStub hu hh' ha hℓ hm he hv h)
  exact Nat.not_le_of_gt hd' (lowerStub (by omega) ha hh hc he hr h)


theorem TipRoom.matched (h : TipRoom G U T S f q ℓ r) : Matched (port G f) (board U T S S) := by
  apply Classical.byContradiction; intro hf
  have ht := h.terms
  have hs := h.stub
  have hl := h.hi
  obtain ⟨A,Dₛ,R₀,hc⟩ := pinCut (by have :=h.parity;omega) hf
  have ⟨ha,hb,hu,hL⟩ := hc.countPin h
  obtain ⟨a,hea⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm] at hea
  let V := isolatedStub T (living U Dₛ) Dₛ R₀
  have he := hc.price
  have hm := cardMono (show inside V T from fun i hi => hi.1)
  by_cases hv : 0<card V
  · obtain ⟨j,hj⟩ := cardPos hv
    have ⟨h₁,h₂⟩ := hc.priceStub h hj
    have h₃ := h.interior j hj.1
    rw [hea,Nat.add_sub_cancel] at h₂
    rw [hea] at h₁ hb
    unfold V at *
    exact isolatedPrice h.lo h.wide hu hb (e₀:=2*q-ℓ) (by omega) (by omega) hL h.cap
      (Nat.le_of_lt h₃) h₁ h₂ h.price h.tight
  have h₀ := hc.priceTip h
  rw [hea,Nat.add_sub_cancel] at h₀
  rw [hea] at hb
  unfold V at *
  exact noStubPrice h.count h.lo h.wide hu hb (by omega) h₀ h.price h.tight

end
end MixedForest
