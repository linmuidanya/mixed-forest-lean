import MixedForest.FoldExtract

/-! # Counting exterior contacts in the same residual representative -/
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

/-- Charge two specified families of contacts with arbitrary nonnegative
integer weights. They need not be disjoint. -/
theorem sumPieces {T : VSet n} (hd : apart T B) (hd' : apart T U)
    (h : ∀ A, component G T A →
      2*countIn G A + a*contacts G A B + r*contacts G A U ≤ k*card A) :
    2*countIn G T + a*contacts G T B + r*contacts G T U ≤ k*card T := by
  by_cases hz : ∃ x, T x
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨A,ha,hm⟩ := componentAt G hz
    have hh := h A ha
    have hl : card (diffV T A)<card T := cardStrict (diff_in _ _) hz (fun hv => hv.2 hm)
    have hi : apart (diffV T A) B := fun i x => hd _ x.1
    have hi' : apart (diffV T A) U := fun i x => hd' _ x.1
    have hc := sumPieces hi hi' (by
      intro V hu
      apply h
      refine ⟨fun _ hv => (hu.1 _ hv).1,hu.2.1,?_⟩
      intro x y hx hy he
      exact hu.2.2 x y hx ⟨hy,fun hv =>
        (hu.1 _ hx).2 (ha.2.2 y x hv (hu.1 _ hx).1 (adjSym he))⟩ he)
    obtain ⟨he,hc'⟩ := componentSplit ha
    rw [he,contacts_split G ha.1 hd,contacts_split G ha.1 hd',hc',
      Nat.mul_add k,Nat.mul_add a,Nat.mul_add r]
    omega
  have h₀ : noCross G T B := fun x _ hx _ _ => hz ⟨x,hx⟩
  have h₀' : noCross G T U := fun x _ hx _ _ => hz ⟨x,hx⟩
  have h₁ : noCross G T T := fun _ y _ hy _ => hz ⟨y,hy⟩
  rw [h₀.zero,h₀'.zero,h₁.insideZero,Nat.mul_zero a,Nat.mul_zero r];omega
termination_by card T

theorem reachesRim (hg : connected G T) (hi : inside B T) (ha : 0<card B)
    (hc : component G (diffV T B) A) : ∃ x, A x ∧ hasRoot G B x := by
  apply Classical.byContradiction;intro hn
  obtain ⟨x,hx⟩ := hc.2.1.1
  obtain ⟨a,ha⟩ := cardPos ha
  have hm := propagate hg (x:=x) (hc.1 _ hx).1 hx (by
    intro u v hu _ hv he
    by_cases hb : B v
    · exact (hn ⟨u,hu,v,hb,he⟩).elim
    exact hc.2.2 _ _ hu ⟨hv,hb⟩ he)
  exact (hc.1 a (hm a (hi a ha))).2 ha

theorem compRatio (h : apart A B) (ha : 2≤card A)
    (hp : ∀ i j, A i → A j → i≠j →
      card (into G B i)+card (into G B j)≤k) :
    2*contacts G A B≤k*card A := by
  by_cases hh : ∃ i,A i ∧ k<2*card (into G B i)
  · obtain ⟨i,hi,hh⟩ := hh
    have hz := removeOneCard hi
    have hs (j) (hj : without A i j) := hp j i hj.1 hi hj.2
    have hl : 0<card (without A i) := by omega
    obtain ⟨j,hj⟩ := cardPos hl
    have := hs j hj
    have ht := contactsMax (G:=G) (k:=k-card (into G B i))
      (A:=without A i) (B:=B) (fun _ hi => h _ hi.1) (by intro j hj;have := hs j hj;omega)
    rw [contacts_step G h hi,←hz,Nat.mul_succ]
    have hm := Nat.mul_le_mul_left (2*card (into G B i)-k) hl
    have hv : 2*((k-card (into G B i))*card (without A i))+
        2*card (into G B i)≤k*card (without A i)+k := by
      let z := card (into G B i)
      have he : k-z+z=k := by unfold z;omega
      have hf : 2*z-k+k=2*z := by unfold z;omega
      have := congrArg (· * card (without A i)) he
      have := congrArg (· * card (without A i)) hf
      unfold z at *
      grind
    omega
  have he := contactsMax (G:=G) (k:=k/2) h (by intro i hi;have : 2*card (into G B i)≤k := Nat.le_of_not_gt (fun h => hh ⟨i,hi,h⟩);omega)
  have hz := Nat.mul_le_mul_right (card A) (show 2*(k/2)≤k by omega)
  rw [Nat.mul_assoc] at hz
  omega


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem connectedCap (ha : inside A (diffV (free u v) (verts C))) (hc : connected R A)
    (hi : A i) (hj : A j) (hn : i≠j) :
    3*(card (into R (verts C) i)+card (into R (verts C) j))≤2*(2*b+s) := by
  obtain ⟨P,hp,hh,hl⟩ := hc.2 _ _ hi hj
  have hz : 2≤P.length := by
    cases P with
    | nil => simp at hh
    | cons x P =>
      cases P with
      | nil => simp at hh hl;exact (hn (hh.symm.trans hl)).elim
      | cons => simp
  have hv := h.orbit.tailLengths (by have := h.dimensions;omega)
    (pathWiden hp (fun _ hx => (ha _ hx).1))
    (fun _ hi => (ha _ (hp.2.2.1 _ hi)).2) hh hl hz
  rw [←h.len];exact hv.1

theorem weightedCap (hU : inside U (verts C)) (hd : 2≤d) (hk : d+2≤k)
    (hc : ∀ A, inside A (diffV (free u v) (verts C)) → connected R A →
        2*countIn R A+d ≤ d*card A →
        2*countIn R A + a*contacts R A (verts C)+r*contacts R A U ≤ k*card A) :
    2*countIn R (diffV (free u v) (verts C)) +
      a*contacts R (diffV (free u v) (verts C)) (verts C) +
      r*contacts R (diffV (free u v) (verts C)) U ≤ k*(w+d) := by
  obtain ⟨B,hB,hi⟩ := partContaining h.orbit.best.1
  have hm := h.dimensions
  have ht := h.toEdgeResidual.params
  have h₀ : inside (diffV B (verts C)) (diffV (free u v) (verts C)) :=
    fun _ hx => ⟨hB.1 _ hx.1,hx.2⟩
  have h₁ := sumPieces (G:=R) (B:=verts C) (U:=U) (a:=a) (r:=r) (k:=k)
    (T:=diffV B (verts C)) (fun _ hx => hx.2) (fun _ hx hy => hx.2 (hU _ hy)) (by
      intro A ha
      have hz : inside A (diffV (free u v) (verts C)) := fun _ hx => h₀ _ (ha.1 _ hx)
      obtain ⟨z,hz',ha'⟩ := reachesRim hB.2.1 hi (by omega) ha
      apply hc A hz ha.2.1
      apply egCycleBound hd (by have := removeOneCard hz';omega)
      intro P hP
      obtain ⟨Q,hQ,hh,hl⟩ := rootedLength ha.2.1 hz' hP
      have hd := h.tail (i:=z) (k:=Q.length) (j:=Q.getLast hQ.1) ⟨hz _ hz',ha'⟩
        ⟨Q,pathWiden hQ hz,hh,List.getLast?_eq_some_getLast hQ.1,rfl⟩
      omega)
  have h₂ : 2*countIn R (diffV (free u v) B)≤k*card (diffV (free u v) B) := by
    by_cases hz : 0<card (diffV (free u v) B)
    · have hv := componentExterior h.res (by omega) h.avoid h.orbit.best.1 hB hi (by omega) hz
      rw [show F.sum-1-C.length=d+2 by omega] at hv
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hv) (Nat.mul_le_mul_right _ hk)
    rw [emptyCount R (by omega)];omega
  let Z := diffV (free u v) B
  have hn : noCross R Z B := fun i j hx hy he =>
    hx.2 (hB.2.2 j i hy hx.1 (adjSym he))
  have hz : noCross R Z (verts C) := fun i j hx hy => hn i j hx (hi _ hy)
  have hz' : noCross R Z U := fun i j hx hy => hz i j hx (hU _ hy)
  have hz'' : noCross R Z (diffV B (verts C)) := fun i j hx hy => hn i j hx hy.1
  have he : diffV (diffV (free u v) (verts C)) (diffV B (verts C))=Z := by
    funext i;apply propext;unfold Z diffV;have := hi i;grind
  have hs := splitRect R h₀
  rw [he,contacts_comm,hz''.zero] at hs
  rw [contacts_split R h₀ (fun _ hx => hx.2),contacts_split R h₀
    (show apart _ U from fun _ hx hy => hx.2 (hU _ hy)),he,hz.zero,hz'.zero,Nat.add_zero,Nat.add_zero]
  have hb := cardSubtract h₀
  rw [he,show card (diffV (free u v) (verts C))=w+d by omega] at hb
  rw [←hb,Nat.mul_add]
  unfold Z at *;omega

end EdgeCycle


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem unrestricted (hd : 2≤d) (hk : d+2≤k) (hh : 2*p+d≤k) :
    2*E ≤ k*(w+d) := by
  have hu := h.weightedCap (U:=verts C) (a:=2) (r:=0) (fun _ hx => hx) hd hk (by
    intro A hA _ he
    have hs := contactsMax (G:=R) (A:=A) (B:=verts C)
      (fun _ hx => (hA _ hx).2) (fun _ hx => h.cap (hA _ hx))
    have hz := Nat.mul_le_mul_right (card A) hh
    rw [Nat.add_mul,Nat.mul_assoc] at hz
    omega)
  rw [h.exterior];omega

theorem underBudget (hq : 3≤q) (hp : p≤b) : E≤b*(w+d) := by
  have ht := h.toEdgeResidual.params
  have hm := h.dimensions
  have hb := h.stronger hq
  by_cases hd : d≤2
  · have hu := (h.pay hd (k:=2*b) (by omega) (by omega) (by omega)).1
    rw [Nat.mul_assoc] at hu;omega
  have hu := h.weightedCap (U:=verts C) (a:=2) (r:=0) (k:=2*b)
    (fun _ hx => hx) (by omega) (by omega) (by
      intro A hA hc he
      have hj : apart A (verts C) := fun _ hx => (hA _ hx).2
      by_cases ha : 2≤card A
      · have ht := compRatio (G:=R) (k:=2*b-d) hj ha (by
          intro i j hi hj hn
          have := h.connectedCap hA hc hi hj hn;omega)
        rw [Nat.sub_mul] at ht
        have hh := Nat.mul_le_mul_right (card A) (show d≤2*b by omega)
        omega
      have hs := contactsMax (G:=R) hj (fun _ hx => Nat.le_trans (h.cap (hA _ hx)) hp)
      have := Nat.mul_le_mul_left d (show card A≤1 by omega)
      rw [Nat.mul_assoc];omega)
  rw [h.exterior]
  rw [Nat.mul_assoc] at hu
  have hh := Nat.mul_add b w d;omega

theorem noSparse (hq : 3≤q) (hp : p≤1) : False := by
  have ht := h.toEdgeResidual.params
  have hm := h.dimensions
  have hb := h.stronger hq
  by_cases hd : d≤2
  · rcases show d=1 ∨ d=2 by omega with h₁|h₂
    · exact h.sparseOne (by omega) hp h₁
    exact h.sparseTwo (by omega) hp h₂
  have hu := h.unrestricted (k:=d+2) (by omega) (by omega) (by omega)
  have hr := h.prices.2
  rw [firstTax,ite_eq_right (by omega : ¬(q=2 ∧ w=2))] at hr
  have hh := h.toEdgeResidual.boundedWidth (by omega)
  rcases show d=3 ∨ d=4 by omega with rfl|rfl <;> omega
end EdgeCycle

end
end MixedForest
