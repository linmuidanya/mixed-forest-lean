import MixedForest.FoldSlack

/-! # A minimum counterexample has an inexpensive actual edge -/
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

theorem chooseOddToFold (h : IsMixed F) (h₂ : 2∈F) (hl : F.length<matchingBudget F) :
    ∃ a J, 1≤a ∧ F.Perm (2::(2*a+1)::J) ∧ (∀ j∈J, 2≤j) ∧ (2≤a ∨ 0<evenCount J) := by
  by_cases ho : ∃ k∈F, k%2=1 ∧ 5≤k
  · obtain ⟨a,ha,ho,hs⟩ := ho
    have hp := List.perm_cons_erase h₂
    have hi : a ∈ F.erase 2 := (List.mem_cons.mp (hp.mem_iff.mp ha)).resolve_left (by omega)
    have he := hp.trans ((List.perm_cons_erase hi).cons 2)
    refine ⟨a/2,(F.erase 2).erase a,by omega,?_,
      fun j hj => h.1 j (he.mem_iff.mpr (by simp [hj])),.inl (by omega)⟩
    rwa [show 2*(a/2)+1=a by omega]
  obtain ⟨a,J,ha,hp,hj⟩ := actualEdgePerm h h₂
  refine ⟨a,J,ha,hp,hj,.inr ?_⟩
  have he : ∃ k∈J, 4≤k := by
    apply Classical.byContradiction
    intro hh
    have hu : a=1 := by
      apply Classical.byContradiction;intro h'
      exact ho ⟨_,hp.mem_iff.mpr (by simp : 2*a+1∈2::(2*a+1)::J),by omega,by omega⟩
    have hj' : matchingBudget J=J.length := by
      clear hl hp
      induction J with
      | nil => rfl
      | cons i J ih =>
        have hk := hj i (by simp)
        have hi : i<4 := Nat.lt_of_not_ge (fun h => hh ⟨_,by simp,h⟩)
        rw [matchingBudget,List.length_cons,ih (fun i hi => hj _ (by simp [hi]))
          (fun ⟨i,hi,h⟩ => hh ⟨i,by simp [hi],h⟩)]
        omega
    have := hp.length_eq
    have he := (perm_parameters hp).1
    simp only [List.length_cons,matchingBudget] at this he;omega
  obtain ⟨k,hk,hv⟩ := he
  have hf : k%2=0 := by
    apply Classical.byContradiction;intro h'
    exact ho ⟨_,hp.mem_iff.mpr (by simp [hk] : k∈2::(2*a+1)::J),by omega,by omega⟩
  exact count_even_pos.mpr ⟨_,hk,hf⟩

theorem pairFromMean (ha : apart W A) (hw : 2≤card W) (he : contacts G W A≤k*card W) :
    ∃ x y, W x ∧ W y ∧ x≠y ∧ card (into G A x)≤k ∧
      card (into G A x)+card (into G A y)≤2*k := by
  have hx : ∃ x, W x ∧ card (into G A x)≤k := by
    apply Classical.byContradiction;intro hi
    have hy := contactsMin (G:=G) (k:=k+1) ha
      (by intro x hx;exact Nat.lt_of_not_ge (fun h => hi ⟨_,hx,h⟩))
    rw [Nat.add_mul,Nat.one_mul] at hy;omega
  obtain ⟨x,hx,ht⟩ := hx
  apply Classical.byContradiction;intro hn
  have hh := contactsMin (G:=G) (k:=k+(k-card (into G A x)+1))
    (show apart (without W x) A from fun i hi => ha i hi.1)
    (by
      intro y hy
      have : 2*k<card (into G A x)+card (into G A y) :=
        Nat.lt_of_not_ge (fun he => hn ⟨x,y,hx,hy.1,hy.2.symm,ht,he⟩)
      omega)
  have hY := removeOneCard hx
  have hZ := Nat.mul_le_mul_left (k-card (into G A x)+1)
    (show 1≤card (without W x) by omega)
  rw [contacts_step G ha hx,show card W=card (without W x)+1 by omega,
    Nat.mul_add,Nat.mul_one] at he
  rw [Nat.add_mul] at hh
  omega

structure FoldIncident (c : Coloring n) (F : List Nat) (G : Graph n)
    (W A B : VSet n) (a : Nat) (J : List Nat) : Prop extends SingleFold c G W A B a J where
  least : Critical F n
  order : F.Perm (2::(2*a+1)::J)
  large : 2≤a ∨ 0<evenCount J
  lengths : ∀ i∈J, 2≤i
  price : mixedValue n F<UsesColors c

theorem Critical.fold (h : Critical F n) (h₂ : 2∈F) (hq : 2≤oddCount F)
    (hc : mixedValue n F<UsesColors c) (hn : ¬HasRainbowCopy c F) :
    ∃ G W A B a J, FoldIncident c F G W A B a J := by
  obtain ⟨a,J,ha,hp,hj,hl⟩ := chooseOddToFold h.mixed h₂ h.long
  have hh := perm_total hp
  rw [List.sum_cons,List.sum_cons] at hh
  have hm := (oneFoldList h.mixed hq hp).1
  have hf := h.order (show ((2*a+2)::J).sum<F.sum by rw [List.sum_cons];omega) hm
  obtain ⟨G,W,A,B,hG⟩ := getSingleFold (foldedCopy hp h.space.1 hf hc)
    (fun ht => hn (rainbowContain (perm_contained hp) ht)) ha
  exact ⟨_,_,_,_,_,_,hG,h,hp,hl,hj,hc⟩


namespace FoldIncident
variable (h : FoldIncident c F G W A B a J)
include h

theorem parameters :
    n+1=F.sum+card W ∧ matchingBudget F=matchingBudget J+a+1 ∧
    oddCount F=oddCount J+1 ∧ J.length≤oddCount F := by
  have hs := perm_total h.order
  rw [List.sum_cons,List.sum_cons] at hs
  obtain ⟨hh,ho,he⟩ := perm_parameters h.order
  simp only [oddCount,evenCount,matchingBudget] at hh ho he
  have := h.sizes.1
  have := h.least.twoEvens
  have := count_components J
  omega

theorem inexpensive (hw : 3≤card W) :
    ∃ x y, W x ∧ W y ∧ x≠y ∧ deg G x ≤ matchingBudget F-2 ∧
      deg G x+deg G y≤2*(matchingBudget F-2) := by
  obtain ⟨x,y,hx,hy,hn,hm,hp⟩ := pairFromMean h.toSingleFold.stack.apart' (by omega)
    (h.toSingleFold.stack.mean h.lengths hw)
  have := h.toSingleFold.degree hx
  have := h.toSingleFold.degree hy
  have := h.parameters
  exact ⟨_,_,hx,hy,hn,by omega,by omega⟩

theorem ordinary (hw : 3≤card W) :
    ∃ U, inside U W ∧ card W ≤ card U + oddCount F ∧
      ∀ x, U x → deg G x+oddCount F+1 ≤ matchingBudget F := by
  have hn := peelForbidden h.toSingleFold h.large h.lengths hw
    (by rw [←perm_value h.order];exact h.price) h.least.host
  obtain ⟨U,hu,hl,hh⟩ := h.toSingleFold.stack.light h.lengths hn
  have hp := h.parameters
  refine ⟨U,hu,by omega,?_⟩
  intro x hx
  have := hh x hx
  have := h.toSingleFold.degree (hu _ hx)
  omega

theorem residualLoss (hw : 3≤card W) (hr : Reserved c R u v (allV n)) :
    UsesColors c ≤ countIn R (free u v)+2*(matchingBudget F-2)+1 ∧
    (oddCount F+2≤card W →
       UsesColors c + 2*oddCount F ≤ countIn R (free u v)+2*matchingBudget F-1) := by
  obtain ⟨x,y,hx,hy,hn,_,ht⟩ := h.inexpensive hw
  have hi := reserveVs hr h.full hn
  refine ⟨by omega,?_⟩
  intro hl
  obtain ⟨U,hu,hL,he⟩ := h.ordinary hw
  obtain ⟨i,j,hi,hj,hij⟩ := twoVerts (A:=U) (by omega)
  have h₁ := he i hi;have h₂ := he j hj
  have := reserveVs hr h.full hij
  omega

theorem transition (hw : 3≤card W) : edgeBand F n := by
  have hs := h.least.space.1
  have hp := h.price
  have h₂ : 2∈F := h.order.mem_iff.mpr (by simp)
  have hm := h.least.mixed
  obtain ⟨x,y,_,_,_,hd,_⟩ := h.inexpensive hw
  have hu := h.parameters
  have ht : F.sum<n-1 := by omega
  have hn : ¬HasRainbowCopy c F :=
    fun he => h.no (rainbowContain (perm_contained h.order.symm) he)
  have he := solePrice h.full hn x
  have h₀ : card (soleNeighbors c G x)≤deg G x :=
    cardMono (show inside (soleNeighbors c G x) (neighbors G x) from fun _ h => h.1)
  rw [h.least.host (by omega) hm (by omega),mixedValue_general (.inr ht)] at he
  rw [mixedValue_general (.inr hs)] at hp
  have h₁ : F.contains 2=true := List.contains_iff_mem.mpr h₂
  rw [h₁,ite_eq_left rfl] at he hp
  have hx := splitStep (show matchingBudget F-2<n by
    have := sum_eq_twice_budget_add_oddCount F;omega)
  unfold edgeBand soleExtra
  rw [← show F.sum-2-1=F.sum-3 by omega]
  omega

end FoldIncident

end
end MixedForest
