import MixedForest.RestoreWindow

/-! # Charging edges on consecutive degree levels -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem addAtLeast {S : VSet n} (hi : inside T S) (hl : ∀ x, S x → ¬T x → d ≤ deg G x) :
    countIn G (outside S) + d * (card S - card T) + countIn G T ≤
      countIn G S + countIn G (outside T) := by
  by_cases hx : ∃ x, S x ∧ ¬ T x
  · obtain ⟨x,hx,hx'⟩ := hx
    have ih : inside T (without S x) :=
      fun v hv => ⟨hi v hv,by intro h; subst v; exact hx' hv⟩
    have hd := removeOneCard hx
    have hp := cardMono ih
    have hs := countStep (R:=G) hx
    have hm := addAtLeast ih (fun v hv => hl v hv.1)
    rw [show card S-card T=card (without S x)-card T+1 by omega,Nat.mul_add,Nat.mul_one]
    have he := hl _ hx hx'
    omega
  have he : S=T := by funext x; exact propext ⟨fun h => Classical.byContradiction (fun hn => hx ⟨x,h,hn⟩),hi x⟩
  subst S
  simp [Nat.add_comm]
termination_by card S
decreasing_by have := removeOneCard hx;omega

def band (G : Graph n) (k d : Nat) : VSet n := fun v => k ≤ deg G v ∧ deg G v ≤ d

theorem bandCard (G : Graph n) (hk : k ≤ d+1) :
    card (band G k (d+1)) = card (band G k d) + atLevel G (d+1) := by
  apply partCardSplit (V:=levelSet G (d+1))
  · intro x hx hx'
    unfold band levelSet at *;omega
  · intro x;unfold band levelSet; omega

theorem bandBound (hr : rep c G) (ha : Level c G d) (_hk : k ≤ d) (hn : 0 < n)
    (hz : 0 < card (band G k d)) :
    countIn G (band G k d) + size G + 2 ≤ n + card (band G k d) + countIn G (outside (band G k d)) := by
  have hi : inside (band G k d) (lowerRows G d) := fun _ h => h.2
  have ht : noTriangle c (band G k d) := fun x y z hx hy hz => ha.no _ _ _ (hi _ hx) (hi _ hy) (hi _ hz)
  have hs : spokeRule c G (band G k d) := fun a x y hx hy => ha.spokes a x y (hi _ hx) (hi _ hy)
  have h1 := hs.edgeBound hr.1 ht hn
  have h2 := Nat.le_trans (rainbowBound hr.1 _) ht.bound
  omega

theorem bandStep (G : Graph n) (hk : k ≤ d+1) :
    countIn G (outside (band G k (d+1))) + (d+1) * atLevel G (d+1) + countIn G (band G k d) ≤
      countIn G (band G k (d+1)) + countIn G (outside (band G k d)) := by
  have hi : inside (band G k d) (band G k (d+1)) := fun _ h => ⟨h.1, Nat.le_succ_of_le h.2⟩
  have h := addAtLeast (G:=G) (d:=d+1) hi (by intro x hx hx';unfold band at *;omega)
  rw [bandCard G hk,Nat.add_sub_cancel_left] at h
  exact h

theorem bandStart (G : Graph n) (k : Nat) :
    card (band G k k)=atLevel G k ∧
    size G + countIn G (band G k k) ≥ countIn G (outside (band G k k)) + k*atLevel G k := by
  have he : band G k k=levelSet G k := by funext x; apply propext;unfold band levelSet;omega
  rw [he]
  exact ⟨rfl,atLeast (fun v (h : levelSet G k v) => Nat.le_of_eq h.symm)⟩

theorem chargeTwo (hr : rep c G) (ha : Level c G (d+1)) (hn : 0 < n) (hd : 1 ≤ d)
    (hz : 1 ≤ atLevel G (d+1)) :
    (d-1)*atLevel G d + d*atLevel G (d+1) + 2 ≤ n := by
  have ⟨hc,h1⟩ := bandStart G d
  have h2 := bandStep G (show d ≤ d+1 by omega)
  have hc' := bandCard G (show d ≤ d+1 by omega)
  have h3 := bandBound hr ha (show d ≤ d+1 by omega) hn (by omega)
  rw [Nat.add_mul,Nat.one_mul] at h2
  rw [Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right (atLevel G d) hd
  omega

theorem chargeThree (hr : rep c G) (ha : Level c G (d+2)) (hn : 0 < n) (hd : 1 ≤ d)
    (hz : 1 ≤ atLevel G (d+2)) :
    (d-1)*atLevel G d + d*atLevel G (d+1) + (d+1)*atLevel G (d+2) + 2 ≤ n := by
  have ⟨hc,h1⟩ := bandStart G d
  have h2 := bandStep G (show d ≤ d+1 by omega)
  have h3 := bandStep G (d:=d+1) (show d ≤ d+2 by omega)
  have hc' := bandCard G (show d ≤ d+1 by omega)
  have hc'' := bandCard G (d:=d+1) (show d ≤ d+2 by omega)
  rw [show d+1+1=d+2 from rfl] at h3 hc''
  have h4 := bandBound hr ha (show d ≤ d+2 by omega) hn (by omega)
  rw [Nat.add_mul,Nat.one_mul] at h2
  rw [show d+2=d+1+1 from rfl,Nat.add_mul,Nat.one_mul,show d+1+1=d+2 from rfl] at h3
  rw [Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right (atLevel G d) hd
  omega


theorem windowSmall (w : RestoreWindow N d q n D) (hr : rep c G)
    (h : Trial c J N D) (hd : 5 ≤ d) (h₀ : Level c G d)
    (hf : ∀ i, d ≤ i → Level c G i → i-d < atLevel G i) :
    (d-2)*atLevel G (d-1) + (d-1)*atLevel G d + 2 ≤
      2*d+q+5+(if d=5 then 1 else 0) := by
  have h₂ : 0 < n := by have := h.host;have := h.order; omega
  have hx : 1 ≤ atLevel G d := by have := hf d (by omega) h₀;omega
  by_cases hs : D < max (3*d+5) (N+2*d-1)
  · have hp := chargeTwo (d:=d-1) hr (by rw [Nat.sub_add_cancel (by omega : 1≤d)];exact h₀) h₂
      (by omega) (by rw [Nat.sub_add_cancel (by omega : 1≤d)];exact hx)
    rw [Nat.sub_sub,show 1+1=2 from rfl,Nat.sub_add_cancel (by omega : 1≤d)] at hp
    exact Nat.le_trans hp (w.third hs)
  have h₁ : Level c G (d+1) := h.admissible hr (by omega) (by omega)
  have hz : 2 ≤ atLevel G (d+1) := by have := hf (d+1) (by omega) h₁;omega
  by_cases hL : D < max (3*d+8) (N+2*d+1)
  · have hu := w.second hL
    have hh := chargeThree (d:=d-1) hr
      (by rw [show d-1+2=d+1 by omega]; exact h₁) h₂ (by omega)
      (by rw [show d-1+2=d+1 by omega];omega)
    rw [Nat.sub_sub,show 1+1=2 from rfl,show d-1+2=d+1 by omega,Nat.sub_add_cancel (by omega : 1≤d)] at hh
    have ha := Nat.mul_le_mul_left d hz
    omega
  have he : Level c G (d+2) := h.admissible hr (by omega) (by omega)
  have ht : 3 ≤ atLevel G (d+2) := by have := hf (d+2) (by omega) he;omega
  have hc := chargeThree hr he h₂ (by omega) (by omega)
  have hy := Nat.mul_le_mul_left (d-1) hx
  have hz' := Nat.mul_le_mul_left d hz
  have ht' := Nat.mul_le_mul_left (d+1) ht
  have := w.host
  omega

theorem levelChoice (w : RestoreWindow N d q n D)
    (h : Trial c J N D) (hb : Balanced c G) (hr : RestoreData N d q b η) :
    (∃ i, d ≤ i ∧ Level c G i ∧ atLevel G i ≤ i-d) ∨
    (Level c G d ∧ 1 ≤ atLevel G d ∧
      (atLevel G d + atLevel G (d-1) ≤ 4 ∨ d=5 ∧ atLevel G d=1)) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  have hf : ∀ i, d ≤ i → Level c G i → i-d < atLevel G i :=
    fun i hi hh => Nat.lt_of_not_ge fun h' => hn ⟨i,hi,hh,h'⟩
  have hd := hr.range.1
  have hq := hr.range.2.2.2.1
  have h₀ := h.levelOne hb hd w.first w.triangle w.base w.spokes
  have hx := hf d (by omega) h₀
  refine ⟨h₀,by omega,?_⟩
  have hp := windowSmall w hb.full h hd h₀ hf
  by_cases hs : atLevel G d + atLevel G (d-1) ≤ 4
  · exact .inl hs
  have hmul := Nat.mul_le_mul_left (d-2) (by omega : 5 ≤ atLevel G d + atLevel G (d-1))
  rw [Nat.mul_add] at hmul
  have hs' : (d-1)*atLevel G d = (d-2)*atLevel G d + atLevel G d := by
    rw [show d-1=d-2+1 by omega,Nat.add_mul,Nat.one_mul]
  split at hp <;> omega

end
end MixedForest
