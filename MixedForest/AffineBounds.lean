import MixedForest.CrossBudget

/-! # A uniform comparison at the real crossover -/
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

def lamp (q t : Nat) := 105*q+85+13*t
def wedge (q t d : Nat) := 9*q+9+t+4*d

def capTest (q d t s x y : Nat) :=
  20000*x*(y+6)+s*s+10000*(d+5)*wedge q t d+20*s*lamp q t ≤
    2000*x*lamp q t+80000

def dblCap (den M fee x y : Nat) :=
   2*fee+x*den*(y+3)≤x*M+2*den

theorem lampBound (hq : 7≤q) (hη : η≤1) (ht : 4*q+t=2*b) :
    2*b*lamp q t ≤ 20*crossRows q b η := by
  have := crossRowsExact (q:=q) (b:=b) (by omega) hη
  have h : 2*q≤b := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : t=2*v := by omega
  subst t
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold lamp
  grind

theorem wedgeBound (hq : 7≤q) (hp : η=1 ∨ η=0 ∧ 2*q+2≤b) (ht : 4*q+t=2*b) :
    4*(rimWidth q b η+2*b*d)≤2*b*wedge q t d := by
  have := rimHigh hq (by omega) hp
  have := congrArg (b*·) ht
  unfold wedge
  grind

theorem chargeCap {M den : Nat}
    (hl : den*lamp q t≤20*M) (hw : 4*W₀≤den*wedge q t d)
    (he : 8*fee≤4*k*M+k*k*den+4*(d+5)*W₀)
    (hk : 100*k≤s) (hu : s≤100*α) (hp : capTest q d t s α (2*m)) :
    dblCap den M fee α m := by
  have := Nat.mul_le_mul_right den (Nat.mul_le_mul hk hk)
  have := Nat.mul_le_mul_right M hk
  have := Nat.mul_le_mul_left (d+5) hw
  have := Nat.mul_le_mul_left (100*α-s) hl
  have := congrArg (·*(den*lamp q t)) (Nat.sub_add_cancel hu)
  have := congrArg (·*M) (Nat.sub_add_cancel hu)
  have := Nat.mul_le_mul_left den hp
  unfold dblCap capTest at *
  grind


variable {Γ Ω a₀ : Nat}
namespace Strip
variable (h : Strip n q b η ℓ d p w r E Γ Ω σ a₀)
include h


theorem viaCap (ht : 4*q+t=2*b) (hk : 100*(q+2-d+(b-p))≤s)
    (hu : s≤100*α) (hp : capTest q d t s α (2*m)) :
    dblCap (2*b) (crossRows q b η) (scaledCost n q b η E) α m := by
  have := h.parity
  have hg := h.broad (Nat.le_refl _)
  simp only [broadCap,coarseCore,Nat.mul_zero,Nat.zero_add] at hg
  exact chargeCap (lampBound h.many (by omega) ht) (wedgeBound h.many h.parity ht) hg hk hu hp
end Strip


theorem weakBend {a b c d e x l u : Nat}
    (hl : a*l*l+b*l+c≤d+e*l) (hu : a*u*u+b*u+c≤d+e*u)
    (hx : l≤x) (hx' : x≤u) : a*x*x+b*x+c≤d+e*x := by
  have := bend (a:=a) (b:=b) (c:=c) (d:=d+1) (e:=e) (l:=l) (u:=u)
    (by omega) (by omega) hx hx'
  omega

theorem capInDepth {x y : Nat}
    (h₁ : capTest q 1 t (k*(q+1)) x y)
    (h₂ : capTest q q t (k*2) x y)
    (hl : 1≤d) (hu : d≤q) :
    capTest q d t (k*(q+2-d)) x y := by
  have hh := weakBend
    (a:=k*k+40000) (b:=10000*(9*q+29+t))
    (c:=20000*x*(y+6)+k*k*(q+2)*(q+2)+50000*(9*q+9+t)+20*k*(q+2)*lamp q t)
    (d:=2000*x*lamp q t+80000) (e:=2*k*k*(q+2)+20*k*lamp q t)
    (l:=1) (u:=q) (x:=d)
    (by unfold capTest wedge at h₁;grind)
    (by unfold capTest wedge at h₂;grind) hl hu
  have he : q+2-d+d=q+2 := by omega
  have := congrArg (fun i => k*k*i*i) he
  have := congrArg (fun i => k*k*d*i) he
  have := congrArg (fun i => k*lamp q t*i) he
  unfold capTest wedge
  grind

theorem capInShift {x y X Y : Nat}
    (hc : 26000*X≤20000*X*Y)
    (h₁ : capTest q d t₁ s (x+X*t₁) (y+Y*t₁))
    (h₂ : capTest q d t₂ s (x+X*t₂) (y+Y*t₂))
    (hl : t₁≤t) (hu : t≤t₂) :
    capTest q d t s (x+X*t) (y+Y*t) := by
  have hh := Nat.sub_add_cancel hc
  apply (show (20000*X*Y-26000*X)*t*t+
        (20000*(x*Y+X*(y+6))+10000*(d+5)+260*s)*t+
        (20000*x*(y+6)+s*s+10000*(d+5)*(9*q+9+4*d)+20*s*(105*q+85)) ≤
          (2000*x*(105*q+85)+80000) + (26000*x+2000*X*(105*q+85))*t →
       capTest q d t s (x+X*t) (y+Y*t) by
         have := congrArg (fun i => i*t*t) hh
         unfold capTest wedge lamp;grind)
  apply weakBend _ _ hl hu
  · have := congrArg (fun i => i*t₁*t₁) hh
    unfold capTest wedge lamp at h₁;grind
  have := congrArg (fun i => i*t₂*t₂) hh
  unfold capTest wedge lamp at h₂;grind

end
end MixedForest
