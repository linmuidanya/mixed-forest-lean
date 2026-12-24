import MixedForest.BestTile

/-! # One bill across all ordinary and folded blocks -/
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


theorem lowUnion (G : Graph n) (b : Nat) (h : apart A B) :
    card (lowIn G b (unionV A B))=card (lowIn G b A)+card (lowIn G b B) :=
  partCardSplit (by intro x hx hy;exact h x hx.1 hy.1)
    (by intro i;unfold lowIn unionV;grind)

theorem lengthFloor (h : ∀ i∈F,2≤i) : oddCount F≤matchingBudget F := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons k F ih =>
    have := h k (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    rw [matchingBudget,oddCount];omega

theorem TestedStack.bill (h : TestedStack G W B J) (hs : BestTile G W B J)
    (hj : ∀ i∈J, 2≤i) (hn : ¬Removable G W B J)
    (ha : card W ≤ card (lowIn G b W)+2) (hq : q≤2) (hw : 2*q+5≤card W) :
    contacts G W B+q*(matchingBudget J-oddCount J) ≤
      (matchingBudget J-oddCount J)*card W+3*oddCount J+q*card (lowIn G b B) := by
  induction J generalizing B with
  | nil =>
    have he : ¬∃ i,B i := by
      rintro ⟨i,hi⟩;have := removeOneCard hi
      have hi := h.tiles.2;simp at hi;omega
    have hz : noCross G W B := fun _ _ _ hi => False.elim (he ⟨_,hi⟩)
    simp [hz.zero,matchingBudget,oddCount]
  | cons k J ih =>
    have hk := hj k (by simp)
    have hj' : ∀ i∈J,2≤i := fun i hi => hj i (by simp [hi])
    obtain ⟨P,hp,hl,ht⟩ := h.tiles.rest (by omega)
    obtain ⟨h₁,h₂⟩ := hs.first hp hl ht
    have hs := hp.2.2.1
    have ha' := h₁.tile
    have htile : Tiles G (verts P) [k] := ha'
    obtain ⟨hu,hb⟩ := testedPeel h hs (.refl _) htile ht
    have he (i j) (hi : W i) (hj : W j) (hne : i≠j) :
        card (into G (verts P) i)≤k/2-k%2 ∨ card (into G (verts P) j)≤k/2-k%2 := by
      by_cases h₀ : k%2=1
      · have he : k=2*(k/2)+1 := by omega
        have ht' : RowTests G W (verts P) (2*(k/2)+1) := by rw [←he];exact hu
        apply Classical.byContradiction;intro hno
        obtain ⟨Q,U,hx'⟩ := ht'.exchanges (by omega) hi hj hne (by omega) (by omega)
        exact hn ⟨_,_,_,_,_,_,_,by omega,by rw [←he],hs,ht,hi,hj,hx'⟩
      by_cases hd : k/2<card (into G (verts P) i)
      · have := hu.shift hk hi hj hne hd;omega
      omega
    have hl' := blockBill hu (exactSupport hp) hl hk rfl (b:=b)
      (by assumption) (h₁.sites hp hl b) he hq hw
    have hr' := ih hb h₂ hj' (by
      rintro ⟨t,T,F,Q,U,x,y,ht',hπ,hT,hF,hx,hy,ht''⟩
      apply hn
      have hD : diffV (diffV B (verts P)) T = diffV (diffV B T) (verts P) := by
        funext i;apply propext;unfold diffV;grind
      have hs' : inside (verts P) (diffV B T) := fun i h => ⟨hs _ h,fun hh => (hT _ hh).2 h⟩
      have hx' : Tiles G (diffV B T) (k::F) := by
        have hg := htile.1.append hF.1 (fun i hi h => h.1.2 hi)
        refine ⟨hg.mono (by intro i h;exact h.elim (hs' _) (fun h => ⟨h.1.1,h.2⟩)),?_⟩
        have hh := hF.2
        rw [hD] at hh
        have ha' := htile.2
        have := cardSubtract hs'
        simp at ha' ⊢;omega
      exact ⟨t,T,k::F,Q,U,x,y,ht',(hπ.cons k).trans (.swap ..),
        fun _ h => (hT _ h).1,hx',hx,hy,ht''⟩)
    have hc : contacts G W B = contacts G W (verts P) + contacts G W (diffV B (verts P)) := by
      rw [contacts_comm,contacts_split G hs (fun i hi hj => h.apart' i hj hi),
        contacts_comm,contacts_comm G (diffV B (verts P))]
    have hd := lowUnion G b (cutApart B (verts P))
    rw [supportDiff hs] at hd
    have hg := lengthFloor hj'
    have he : matchingBudget (k::J)-oddCount (k::J)=(k/2-k%2)+(matchingBudget J-oddCount J) := by
      rw [matchingBudget,oddCount];omega
    rw [he,oddCount,hc,hd,Nat.mul_add,Nat.add_mul,Nat.mul_add q]
    omega

end
end MixedForest
