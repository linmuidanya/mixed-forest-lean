import MixedForest.NarrowJunction

/-! # Short component sums covering a full turn of the cycle -/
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


theorem Unusable.flip (h : Unusable F k) (hs : k+d+2=F.sum) : Unusable F d := by
  obtain ⟨I,J,hF,hh⟩ := h
  rw [perm_total hF,List.sum_append] at hs
  exact ⟨J,I,hF.trans List.perm_append_comm,by omega⟩

theorem Unusable.first (F : List Nat) : Unusable F 1 :=
  ⟨[],F,.refl _,.inr (.inr rfl)⟩

theorem fiveCount (h : atLeastFour F) :
    3*oddCount F+2*evenCount F ≤ F.count 5+matchingBudget F := by
  induction F with
  | nil => simp [oddCount,evenCount,matchingBudget]
  | cons k F ih =>
    have := h k (by simp)
    have := ih (fun i hi => h _ (by simp [hi]))
    rw [oddCount,evenCount,matchingBudget,List.count_cons]
    by_cases he : k=5
    · subst k;simp;omega
    · rw [ite_eq_right (by simpa using he)];omega

theorem fiveOffset {i : Nat} (h : i≤F.count 5)
    (hk : 5*i=k+3 ∨ 5*i=k+1 ∨ 5*i+1=k) : Unusable F k := by
  obtain ⟨J,hJ⟩ := (List.replicate_sublist_iff.mpr h).exists_perm_append
  have hu : (List.replicate i 5).sum=5*i := by
    clear hJ h hk
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.sum_cons,ih];omega
  exact ⟨_,_,hJ,by rw [hu];exact hk⟩

theorem shiftResidues (_h₀ : 2≤q) (hf : q≤F.count 5) (hc : F.sum=5*q+4)
    (hk : 1≤k) (hl : k<5*q+2) : Unusable F k := by
  by_cases hi : k%5=1 ∨ k%5=2 ∨ k%5=4
  · exact fiveOffset (i:=(k+3)/5) (by omega) (by omega)
  let d := 5*q+2-k
  have hd : d%5=2 ∨ d%5=4 := by unfold d;omega
  exact (fiveOffset (i:=(d+3)/5) (k:=d) (by unfold d;omega) (by omega)).flip (by unfold d;omega)

theorem shiftResiduesExtra (h₀ : 2≤q) (hf : q≤F.count 5+1)
    (hc : F.sum=5*q+6) (hh : Unusable F 3) (hh' : Unusable F 5)
    (hk : 1≤k) (hl : k<5*q+4) :
    Unusable F k ∨ q=2 ∧ k=7 := by
  let d := 5*q+4-k
  have hd : k+d+2=F.sum := by unfold d;omega
  by_cases he : k=3 ∨ k=5 ∨ d=3 ∨ d=5
  · left;rcases he with e|e|e|e
    · exact e ▸ hh
    · exact e ▸ hh'
    · exact hh.flip (by omega)
    · exact hh'.flip (by omega)
  by_cases hi : k%5=1 ∨ k%5=2 ∨ k%5=4
  · by_cases hn : (k+3)/5≤q-1
    · exact .inl (fiveOffset (i:=(k+3)/5) (by omega) (by omega))
    by_cases hv : q=2 ∧ k=7
    · exact .inr hv
    exact .inl ((fiveOffset (i:=(d+3)/5) (k:=d) (by omega) (by omega)).flip (by omega))
  by_cases hv : q=2 ∧ k=7
  · exact .inr hv
  exact .inl ((fiveOffset (i:=(d+3)/5) (k:=d) (by omega) (by omega)).flip (by omega))


theorem NoPairCase.shortShifts (h : NoPairCase c F q b η)
    (hq : 2≤q) (hb : b≤2*q+1) (hp : 0<k) (hk : k+2<F.sum) :
    Unusable F k ∨ q=2 ∧ b=5 ∧ k=7 := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := h.params
  have h₄ := fiveCount h.sizes
  have h₅ := h.odds
  have h₆ := h.budget
  have he := count_even_pos.mpr h.mixed.2.2
  by_cases hl : b=2*q
  · exact .inl (shiftResidues hq (by omega) (by omega) hp (by omega))
  have hm : 4∈F ∨ 6∈F := by
    apply Classical.byContradiction;intro hn
    have := oddEvenBudget h.sizes (a:=2) (d:=4)
      (fun _ hi ha => by have := h.sizes _ hi;omega) (by
        intro i hi hx;have := h.sizes i hi
        have hi' : i≠4 ∧ i≠6 := ⟨fun e => hn (.inl (e ▸ hi)),fun e => hn (.inr (e ▸ hi))⟩
        omega)
    omega
  have ha : Unusable F 3 ∧ Unusable F 5 := by
    rcases hm with hm|hm
    · have hx : F.Perm ([4]++F.erase 4) := List.perm_cons_erase hm
      exact ⟨⟨_,_,hx,.inr (.inl rfl)⟩,⟨_,_,hx,.inr (.inr rfl)⟩⟩
    · have hx : F.Perm ([6]++F.erase 6) := List.perm_cons_erase hm
      exact ⟨⟨_,_,hx,.inl rfl⟩,⟨_,_,hx,.inr (.inl rfl)⟩⟩
  rcases shiftResiduesExtra hq (by omega) (by omega) ha.1 ha.2 hp (by omega) with hx|hx
  · exact .inl hx
  · exact .inr ⟨hx.1,by omega,hx.2⟩

theorem Orbit.reaches (h : Orbit G S C f)
    (hi : i∈C) (hj : j∈C) (hne : i≠j) :
    ∃ k, 0<k ∧ k<C.length ∧ jump f k i=j := by
  obtain ⟨P,hp,he⟩ := h.top hi
  have hmem : j∈P := (List.mem_cons.mp (he.mem_iff.mp hj)).resolve_left hne.symm
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp hmem
  exact ⟨(i::L).length,by simp,by rw [he.length_eq];simp,
    hp.jumpHead (P:=i::L) (Q:=j::R) rfl rfl⟩

theorem NoPairCase.oppositeOnly (h : NoPairCase c F q b η)
    (hq : 2≤q) (hb : b≤2*q+1) (hr : rep c G) (hc : Orbit G (allV n) C f)
    (hl : C.length+2=F.sum) (hx : x∉C) (hy : y∉C) (hne : x≠y)
    (ha : into G (verts C) x i) (hd : into G (verts C) y j) (hi : i≠j) :
    q=2 ∧ b=5 ∧ jump f 7 i=j := by
  obtain ⟨r,hr',hu,he⟩ := hc.reaches ha.1 hd.1 hi
  rcases h.shortShifts hq hb hr' (by omega) with ht|⟨e₁,e₂,rfl⟩
  · exact (hc.blocks (fun ha => h.avoids (ha.rainbowCopy hr)) hl hr' hu ht hx hy hne ha
      (by rw [he];exact hd.2)).elim
  · exact ⟨e₁,e₂,he⟩

end
end MixedForest
