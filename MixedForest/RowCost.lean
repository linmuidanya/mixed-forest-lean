import MixedForest.TailBand

/-! # Additive contact weights and the one possible heavy bridge -/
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

structure Tallied (W : VSet n) (Φ : VSet n → Nat) (ω : Fin n → Nat) : Prop where
  zero : ∀ X,inside X W → (¬∃ x,X x) → Φ X=0
  step : ∀ X,inside X W → ∀ x,X x → Φ X=Φ (without X x)+ω x
  split : ∀ X Y,inside X W → inside Y X → Φ X=Φ Y+Φ (diffV X Y)

theorem Tallied.maxCost {X : VSet n} (h : Tallied W Φ ω) (hi : inside X W)
    (ht : ∀ x,X x → ω x≤cap) : Φ X ≤ cap*card X := by
  by_cases hh : ∃ x,X x
  · obtain ⟨x,hx⟩ := hh
    have hl : card (without X x)<card X := by have := removeOneCard hx;omega
    have hs := h.maxCost (X:=without X x)
      (fun _ h => hi _ h.1) (fun _ h => ht _ h.1)
    rw [h.step X hi x hx,←removeOneCard hx,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hs (ht _ hx)
  rw [h.zero X hi hh];omega
termination_by card X

theorem Tallied.lightCost {X : VSet n} (h : Tallied W Φ ω) (hi : inside X W)
    (ht : ∀ x,X x → 2*ω x+r≤2*cap) :
    2*Φ X+r*card X≤2*cap*card X := by
  by_cases hh : ∃ x,X x
  · obtain ⟨x,hx⟩ := hh
    have hl : card (without X x)<card X := by have := removeOneCard hx;omega
    have hs := h.lightCost (X:=without X x)
      (fun _ h => hi _ h.1) (fun _ h => ht _ h.1)
    rw [h.step X hi x hx,←removeOneCard hx,Nat.mul_add r,Nat.mul_add (2*cap),
      Nat.mul_one,Nat.mul_one]
    have := ht x hx;omega
  have hz : card X=0 := by
    apply Nat.eq_zero_of_not_pos;intro hh';exact hh (cardPos hh')
  rw [h.zero X hi hh,hz];simp
termination_by card X

theorem contactTally (G : Graph n) (hh : apart W A) :
    Tallied W (fun X => contacts G X A) (fun x => card (into G A x)) := by
  refine ⟨?_,fun X hi x hx => contacts_step G (fun _ h => hh _ (hi _ h)) hx,
    fun X Y hi hu => contacts_split G hu (fun _ h => hh _ (hi _ h))⟩
  intro X _ hn
  exact (show noCross G X A from fun i _ hi _ _ => hn ⟨i,hi⟩).zero

theorem Tallied.add {Ψ : VSet n → Nat} {θ : Fin n → Nat}
    (h : Tallied W Φ ω) (h' : Tallied W Ψ θ) :
    Tallied W (fun X => Φ X+Ψ X) (fun x => ω x+θ x) := by
  constructor
  · intro X hi hn;rw [h.zero X hi hn,h'.zero X hi hn]
  · intro X hi x hx; rw [h.step X hi x hx,h'.step X hi x hx];omega
  intro X Y hi hu;rw [h.split X Y hi hu,h'.split X Y hi hu];omega

theorem Tallied.mul (h : Tallied W Φ ω) (k : Nat) :
    Tallied W (fun X => k*Φ X) (fun x => k*ω x) := by
  constructor
  · intro X hi hn;rw [h.zero X hi hn,Nat.mul_zero]
  · intro X hi x hx; rw [h.step X hi x hx,Nat.mul_add]
  intro X Y hi hu;rw [h.split X Y hi hu,Nat.mul_add]

def Rich (G : Graph n) (A X : VSet n) :=
  ∃ x y,X x ∧ X y ∧ adj G x y ∧ highRow G A x

def sparseRich (G : Graph n) (A W : VSet n) :=
  ∀ X Y,inside X W → inside Y W → apart X Y → Rich G A X → Rich G A Y → False

structure Rates (G : Graph n) (A W : VSet n) (ω : Fin n → Nat)
    (d cap r δ : Nat) : Prop where
  once : δ=0 ∨ sparseRich G A W
  shallow : d=1 → Shallow G A
  base : ∀ x,W x → ω x≤cap
  leaf : d=1 → ∀ x,W x → ¬hasRoot G A x → ω x+r≤cap
  light : 2≤d → ∀ x,W x → ¬highRow G A x → 2*ω x+(d+1)*r≤2*cap
  edge : ∀ x y,W x → W y → adj G x y →
    (d=1 ∨ (highRow G A x ∧ highRow G A y)) →
    (δ=0 ∨ (¬highRow G A x ∧ ¬highRow G A y)) → ω x+ω y+r≤2*cap


def hot (G : Graph n) (A : VSet n) (d : Nat) (x : Fin n) : Prop :=
  if d=1 then hasRoot G A x else highRow G A x

def extraBridge (G : Graph n) (A X : VSet n) (r δ : Nat) :=
  if Rich G A X then r*δ else 0

namespace Rates
variable (hr : Rates G A W ω d cap r δ)
include hr

theorem shortPath (h : TailBand G A W d) (hp : pathOn G W P) (h₁ : P.head?=some x)
    (h₂ : P.getLast?=some y) (hx : hot G A d x) (hy : hot G A d y) : P.length<3 := by
  unfold hot at hx hy
  by_cases hd : d=1
  · rw [ite_eq_left hd] at hx
    rcases P with _|⟨a,_|⟨b,_|⟨v,L⟩⟩⟩ <;> try simp; done
    simp at h₁;subst a
    have h₃ := indexAdj (i:=0) (x:=x) (y:=b) hp.2.2.2 hp.2.1 rfl rfl
    have h₄ := indexAdj (i:=1) (x:=b) (y:=v) hp.2.2.2 hp.2.1 rfl rfl
    have h' : v=x := hr.shallow hd x b v
      ⟨h.apart _ (hp.2.2.1 _ (by simp [verts])),hx⟩
      (h.apart _ (hp.2.2.1 _ (by simp [verts])))
      (h.apart _ (hp.2.2.1 _ (by simp [verts]))) h₃ h₄
    subst v
    have := hp.2.1;simp at this
  rw [ite_eq_right hd] at hx hy
  exact Nat.lt_of_not_ge (fun hl => h.long _ x y hp h₁ h₂ hl hx hy)

theorem coldPrice (hd : 1≤d) (hx : W x) (hn : ¬hot G A d x) :
    2*ω x+(d+1)*r≤2*cap := by
  unfold hot at hn
  by_cases h : d=1
  · rw [ite_eq_left h] at hn
    have := hr.leaf h _ hx hn
    rw [h];omega
  rw [ite_eq_right h] at hn
  exact hr.light (by omega) x hx hn

theorem near (h : TailBand G A W d) (hi : inside X W) (hc : connected G X)
    (hx : X x) (hy : X y) (hn : x≠y)
    (hx' : hot G A d x) (hy' : hot G A d y) : adj G x y := by
  obtain ⟨P,hp,h₁,h₂⟩ := hc.2 x y hx hy
  have hs := hr.shortPath h (pathWiden hp hi) h₁ h₂ hx' hy'
  have := pathDistinctLength h₁ h₂ hn
  rcases P with _|⟨a,_|⟨b,_|⟨z,L⟩⟩⟩ <;> simp at hs this <;> try omega
  simp at h₁ h₂
  subst a;subst b
  exact indexAdj (i:=0) hp.2.2.2 hp.2.1 rfl rfl

theorem twoHot (h : TailBand G A W d) (hi : inside X W) (hc : connected G X)
    (hx : X x) (hy : X y) (hn : x≠y) (hx' : hot G A d x) (hy' : hot G A d y)
    (hz : X z) (hz' : hot G A d z) : z=x ∨ z=y := by
  apply Classical.byContradiction;intro hh
  have h₁ := hr.near h hi hc hx hy hn hx' hy'
  have h₂ := hr.near h hi hc hy hz (fun he => hh (.inr he.symm)) hy' hz'
  have := hr.shortPath h
    (path3 (hi _ hx) (hi _ hy) (hi _ hz) h₁ h₂ (fun he => hh (.inl he.symm)))
    (x:=x) (y:=z) rfl rfl hx' hz'
  simp at this

theorem paidEdge (hi : inside X W)
    (hx : X x) (hy : X y) (he : adj G x y)
    (hx' : hot G A d x) (hy' : hot G A d y) :
    ω x+ω y+r ≤ 2*cap+extraBridge G A X r δ := by
  have ha : d=1 ∨ (highRow G A x ∧ highRow G A y) := by
    unfold hot at hx' hy'; split at hx' <;> grind
  by_cases hb : δ=0 ∨ (¬highRow G A x ∧ ¬highRow G A y)
  · exact Nat.le_add_right_of_le (hr.edge x y (hi _ hx) (hi _ hy) he ha hb)
  have hc : Rich G A X := by
    by_cases h₁ : highRow G A x
    · exact ⟨x,y,hx,hy,he,h₁⟩
    exact ⟨y,x,hy,hx,adjSym he,Classical.byContradiction
      (fun h₂ => hb (.inr ⟨h₁,h₂⟩))⟩
  have ht : 1≤δ := Nat.pos_of_ne_zero (fun h => hb (.inl h))
  rw [extraBridge,ite_eq_left hc]
  have := Nat.le_mul_of_pos_right r ht
  have := hr.base x (hi _ hx); have := hr.base y (hi _ hy)
  omega

end Rates

end
end MixedForest
