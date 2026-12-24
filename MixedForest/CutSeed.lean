import MixedForest.Inflate

/-! # A host edge away from the least-degree hub -/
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


theorem afterSingleColor (hr : rainbow c G) {a : Nat}
    (hi : subgraph (EvenForest.discard c G [a]) R) (A B : VSet n) :
    holes R A B≤holes G A B+1 ∧
    ∀ i, card (into G B i)≤card (into R B i)+1 := by
  constructor
  · have hf : rainbow c (bipart G A B) := rainbowSub hr (fun _ h => h.1)
    have ht := discardLoss hf (allV n) [a]
    rw [countAllEdges,countAllEdges] at ht
    have hg : subgraph (EvenForest.discard c (bipart G A B) [a]) (bipart R A B) :=
      fun _ h => ⟨hi _ ⟨h.1.1,h.2⟩,h.1.2⟩
    have := monoSize hg
    unfold holes contacts
    simp only [List.length_singleton] at ht
    omega
  intro i
  let T := plusRoot B i
  have hv : T i := .inl rfl
  have he (G : Graph n) : into G T i=into G B i := by
    funext v;apply propext
    exact ⟨fun h => ⟨h.1.resolve_left (adjNe h.2).symm,h.2⟩,fun h => ⟨.inr h.1,h.2⟩⟩
  have ht := degreeBanIn hr i T [a]
  rw [←intoEq G hv,←intoEq _ hv,he,he,List.length_singleton] at ht
  exact Nat.le_trans ht (Nat.add_le_add_right (cardMono (by
    rintro j ⟨hj,e,he',hg⟩
    exact ⟨hj,e,he',hi _ hg⟩)) 1)

theorem reducedRows (G : Graph n) (ha : apart A B) (hx : B x) (hy : B y) (hn : x≠y)
    (hx' : card (into G A x)<card A) (hy' : card (into G A y)<card A) :
    holes G A (without (without B x) y)+2≤holes G A B := by
  have hh := holesStep G (show apart B A from fun i h₁ h₂ => ha i h₂ h₁) hx
  have hh' := holesStep G (show apart (without B x) A from fun i h₁ h₂ => ha i h₂ h₁.1)
    (show without B x y from ⟨hy,hn.symm⟩)
  rw [holesFlip G A B,holesFlip G A (without (without B x) y)];omega

theorem chooseSeedRows (ha : apart A B) (hA : 4≤card A) (hB : 10≤card B)
    (hd : holes G A B≤card B) (hU : inside U B) (hl : card B≤card U+2)
    (hu : ∀ i, U i → card (into G A i)<card A)
    (hf : ∀ i, A i → 3≤card (into G B i)) :
    ∃ x y, U x ∧ U y ∧ x≠y ∧ 3≤card (into G A y) ∧
      ∀ i, A i → 3≤card (into G (without (without B x) y) i) := by
  obtain ⟨z,hz⟩ := weakestAt G B (show 0<card A by omega)
  have hs : ∃ X, inside X U ∧ 4≤card X ∧
      ∀ i, A i → 5≤card (into G B i) ∨ ∀ v, X v → ¬adj G i v := by
    by_cases hh : 5≤card (into G B z)
    · exact ⟨U,fun _ h => h,by omega,fun i hi => .inl (Nat.le_trans hh (hz.2 i hi))⟩
    refine ⟨diffV U (into G B z),diff_in _ _,by have := cardAfter U (into G B z);omega,?_⟩
    intro i hi
    by_cases he : i=z
    · subst i;exact .inr (fun v hv h => hv.2 ⟨hU v hv.1,h⟩)
    have := holesStep G ha hz.1
    have := holesBound G (show apart (without A z) B from fun i h => ha i h.1)
      (show without A z i from ⟨hi,he⟩)
    exact .inl (by omega)
  obtain ⟨X,hx,hc,he⟩ := hs
  have hX : inside X B := fun i h => hU i (hx i h)
  obtain ⟨y,hy,hy'⟩ : ∃ y, X y ∧ 3≤card (into G A y) := by
    apply Classical.byContradiction;intro h
    have h₀ : apart B A := fun i h₁ h₂ => ha i h₂ h₁
    have h₂ := holesFloor G (show apart (diffV U X) A from fun i h => h₀ i (hU _ h.1))
      (show inside (diffV U X) (diffV U X) from fun _ h => h)
      (k:=1) (fun i hi => hu i hi.1)
    have h₃ : apart U A := fun i h => h₀ i (hU _ h)
    have h₄ := holesFloor G (show apart X A from fun i h => h₀ i (hX _ h))
      (show inside X X from fun _ h => h) (k:=2) (by
      intro i hi;have : ¬3≤card (into G A i) := fun h' => h ⟨i,hi,h'⟩;omega)
    have h₅ := holesMono G h₀ hU (fun _ h => h)
    rw [holesSplit G h₃ hx,holesFlip G B A] at h₅
    have := cardSubtract hx;omega
  obtain ⟨x,hx',hne⟩ := cardPos (S:=without X y) (by have := removeOneCard hy;omega)
  refine ⟨x,y,hx _ hx',hx _ hy,hne,hy',?_⟩
  intro i hi
  rcases he i hi with hm|hm
  · have := intoRemove G B i x
    have := intoRemove G (without B x) i y
    omega
  apply Nat.le_trans (hf i hi)
  apply cardMono
  intro v hv
  exact ⟨⟨⟨hv.1,fun h => hm _ hx' (h ▸ hv.2)⟩,fun h => hm _ hy (h ▸ hv.2)⟩,hv.2⟩


theorem denseEvenPrefix (hr : rainbow c G) (ha : apart A B) (hA : 4≤card A) (hB : 10≤card B)
    (hd : holes G A B≤card B) (hU : inside U B) (hl : card B≤card U+2)
    (hu : ∀ i, U i → card (into G A i)<card A)
    (hf : ∀ i, A i → 3≤card (into G B i))
    (hk : 2≤k) (hm : 1≤m) (ht : card A=k+m) (hp : card A+6≤card B) :
    HasRainbowCopy c [2*k+1,2*m+2] := by
  obtain ⟨x,y,hx,hy,hne,hy',hmin⟩ := chooseSeedRows ha hA hB hd hU hl hu hf
  obtain ⟨R,hR,hi⟩ := extendRainbow hr
  obtain ⟨H,hH,he,hg⟩ := prescribe hR (L:=[(x,y)]) (by simp [hne]) (by simp)
  let V := without (without B x) y
  have h₁ : B x := hU _ hx
  have h₂ : B y := hU _ hy
  have hv : card V+2=card B := by
    have := removeOneCard h₁
    have := removeOneCard (show without B x y from ⟨h₂,hne.symm⟩)
    unfold V;omega
  have hh : subgraph (EvenForest.discard c G [shade c (x,y)]) H :=
    fun e h => hg e ⟨hi _ h.1,h.2⟩
  have ha' : apart A V := fun i hu hi => ha i hu hi.1.1
  have hc := afterSingleColor hr hh A V
  have hc' := (afterSingleColor hr hh V A).2 y
  have h₀ := reducedRows G ha h₁ h₂ hne (hu _ hx) (hu _ hy)
  change holes G A V+2≤holes G A B at h₀
  have hy₀ : adj H x y := he _ (List.mem_cons.mpr (.inl rfl))
  have ha'' : apart (verts [x,y]) (unionV A V) := by
    intro i hh hm
    rcases hm with h|h
    · have := ha x;have := ha y;simp [verts] at hh;grind
    simp [verts] at hh;exact hh.elim h.1.2 h.2
  have hmin' : ∀ i, A i → 2≤card (into H V i) := by
    intro i hi
    have := hc.2 i
    have : 3≤card (into G V i) := hmin i hi
    omega
  have hh' := oneChainHall (x:=y) ha' hA (by omega) (by omega) (by omega)
    hmin' (path2 (S:=allV n) trivial trivial hy₀) rfl (by omega) ha'' hk hm ht
  rw [show [x,y].length+2*m=2*m+2 by simp [Nat.add_comm]] at hh'
  exact hh'.rainbowCopy hH

end
end MixedForest
