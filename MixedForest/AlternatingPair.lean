import MixedForest.TurnLoss

/-! # A second contact row on a saturated alternating cycle -/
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


theorem saturatedCount (hp : 3≤p) (he₀ : η≤1) (he : η=1 ∨ 5≤p)
    (hw : 3≤w) (hs : 1≤r) (ht : r+2≤p) (h : r+t=p)
    (hm : chooseTwo p+t*(r-t)≤μ)
    (h₁ : 2*(μ+2*p+2)+(2*r+1)≤2*p+(2*r+1)*w)
    (h₂ : 2*(μ+2*p+2)+2*(p-1)*w+(2*r+1) ≤
      2*p+(2*r+1)*w+(rimWidth 1 (p-1) η+2*(p-1))) : False := by
  have ht' : 2≤t := by omega
  have hh : 2*t*(w-1)+2*t*(r-t)+2*η+1≤2*p+3*w-4 := by
    · have hq := widthFormula (b:=p-1) (show 1≤1 by decide) he₀
      have h₃ := twiceChoose p
      have := congrArg (· * w) h
      have := congrArg (t * ·) (Nat.sub_add_cancel (show 1≤w by omega))
      have := congrArg (· * w) (Nat.sub_add_cancel (show 1≤p by omega))
      have := congrArg (fun z => z*z) (Nat.sub_add_cancel (show 1≤p by omega))
      grind

  have hd : p*p+p+4 ≤ (2*r+1)*(w-1) := by
    have := twiceChoose p
    have := congrArg ((2*r+1) * ·) (Nat.sub_add_cancel (show 1≤w by omega))
    grind
  have hw' : p+5≤2*w := by
    apply Classical.byContradiction;intro hn
    have := Nat.mul_le_mul (show 2*r+1+3≤2*p by omega) (show 2*(w-1)≤p+2 by omega)
    have := Nat.mul_le_mul_left (2*r+1) (show 2*(w-1)≤p+2 by omega)
    have := Nat.mul_le_mul_right (p+2) (show 2*r+1+3≤2*p by omega)
    grind
  have hw'' : 4≤p → 6≤w := by
    intro hp';apply Classical.byContradiction;intro hn
    have hg := Nat.mul_le_mul_right (w-1) (show 2*r+1≤2*p-3 by omega)
    have := Nat.mul_le_mul_left (2*r+1) (show w-1≤4 by omega)
    have : 16≤p*p := Nat.mul_le_mul hp' hp'
    have : p=5 → p*p=25 := by intro h;rw [h]
    omega
  by_cases h₄ : 4≤t
  · have := Nat.mul_le_mul_right (w-1) (show 8≤2*t by omega)
    omega
  have := Nat.mul_le_mul_right (r-t) (show 4≤2*t by omega)
  rcases show t=2 ∨ t=3 by omega with ht|ht <;> subst t <;> omega


theorem ThirdCase.secondary (h : ThirdCase c F 1 b η 𝒯 G C x f p w μ)
    (ht : p=b+1) :
    ∃ y, y∉C ∧ x≠y ∧ p≤card (into G (verts C) y)+1 ∧
      inside (into G (verts C) y) (into G (verts C) x) := by
  have hi := h.space
  have hh := h.toNoPairCase.params
  have hc : C.length=2*p := by omega
  have hp : 3≤p := by omega
  obtain ⟨z,hz⟩ := cardPos (S:=without (outside (verts C)) x) (by
    have := removeOneCard (show outside (verts C) x from h.peak.2.1)
    have := h.width;omega)
  obtain ⟨d,⟨y,hy,hne,he⟩,hd⟩ := attain
    (fun t => ∃ y, y∉C ∧ x≠y ∧ card (into G (verts C) y)=t) n
    ⟨_,z,hz.1,hz.2.symm,rfl⟩ (by rintro _ ⟨_,_,_,rfl⟩;exact cardLe _)
  by_cases ha : p≤d+1
  · refine ⟨y,hy,hne,by omega,?_⟩
    exact h.orbit.smallOffMark trivial h.peak.2.1 (by omega) (by rwa [←h.count]) trivial hy
      (by omega)
  let r := max d 1
  have h₀ : 1≤r := by unfold r;omega
  have h₁ : r+2≤p := by unfold r;omega
  obtain ⟨t,h₂⟩ := Nat.exists_eq_add_of_le (show r≤p by omega)
  have h₃ : chooseTwo p+t*(r-t)≤μ := by
    by_cases h' : d=0
    · have hr : r=1 := by simp [r,h']
      have := h.flankCost hc hy hne he (t:=p) (by omega)
      rw [Nat.sub_eq_zero_of_le (show r≤t by omega),Nat.mul_zero]
      omega
    have hr : d=r := by unfold r;omega
    exact h.flankCost hc hy hne (he.trans hr) h₂.symm
  have hh' := h.otherPrices hc (by omega) h₀ (by
    intro i hi he'
    exact Nat.le_trans (hd _ ⟨i,hi,he',rfl⟩) (Nat.le_max_left d 1))
  have hs := h.prices
  rw [hc,show b=p-1 by omega] at hs
  rw [hc] at hh'
  exact (saturatedCount (η:=η) hp (by omega) (by omega) hi.1 h₀ h₁ h₂.symm h₃
    (by omega) (by omega)).elim

end
end MixedForest
