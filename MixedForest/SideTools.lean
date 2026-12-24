import MixedForest.SmallSide

/-! # Connected sides, a third component and a path reserve -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {A B C W : VSet n} {I : List Nat} {P : WalkList n}

theorem distinctPart (hp : component G S A) (hc : ¬connected G S) :
    ∃ B, component G S B ∧ apart A B := by
  have hm : ∃ x, S x ∧ ¬A x := by
    apply Classical.byContradiction;intro he
    have h : S=A := by
      funext x;apply propext
      exact ⟨fun h => Classical.byContradiction (fun ht => he ⟨x,h,ht⟩),hp.1 _⟩
    exact hc (h.symm ▸ hp.2.1)
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨B,hB,hu⟩ := componentAt G hx
  exact ⟨B,hB,separate hp hB hu hx'⟩

theorem thirdPart (ha : component G S A) (hb : component G S B) (hc : apart A B)
    (hs : card A + card B < card S) :
    ∃ C, component G S C ∧ apart A C ∧ apart B C := by
  have hm : ∃ x, S x ∧ ¬unionV A B x := by
    apply Classical.byContradiction;intro he
    have ht : inside S (unionV A B) := fun x hx => Classical.byContradiction
      (fun ht => he ⟨x,hx,ht⟩)
    have := cardMono ht
    rw [sizeDisjoint hc] at this;omega
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨C,hC,hu⟩ := componentAt G hx
  exact ⟨C,hC,separate ha hC hu (fun h => hx' (.inl h)),
    separate hb hC hu (fun h => hx' (.inr h))⟩

theorem pathSufficient (hs : ∃ x, S x)
    (hd : ∀ v, S v → d ≤ degreeIn G S v) : hasPath G S (d+1) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,l,hp,hl⟩ := getPinned G hx
  exact hp.copyLen (by omega) (by have := hd _ hp.mem;have := hp.degree hl;omega)

theorem regularPath (hc : connected G S) (hs : 2*d+1≤card S)
    (he : ∀ z, S z → T z → card T < degreeIn G S z)
    (hd : ∀ z, S z → ¬T z → d≤degreeIn G S z) : hasPath G S (2*d+1) := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨u,v,l,hp,hm,hu,hv⟩ := regularEnds hx he
  apply hp.copyLen (by omega)
  apply Nat.le_of_not_gt;intro h
  have := sumOrSpans hc hp hm (by omega)
  have := hd _ hp.flip.mem hu
  have := hd _ hp.mem hv
  omega

theorem minPath (hc : connected G S) (hs : 2*d+1≤card S)
    (hd : ∀ z, S z → d≤degreeIn G S z) : hasPath G S (2*d+1) :=
  regularPath (T:=fun _ => False) hc hs (by simp) (fun z hz _ => hd _ hz)

theorem groupPacking (hr : rep c G) (hf : F.Perm (I++J))
    (ha : 0<I.sum) (hb : 0<J.sum) (hap : apart S T)
    (h₁ : hasPath G S d) (h₂ : hasPath G T k)
    (h₃ : I.sum≤d) (h₄ : J.sum≤k) : HasRainbowCopy c F :=
  (((Packs.fromLong h₁ ha h₃).append (Packs.fromLong h₂ hb h₄) hap).perm hf.symm).rainbowCopy hr

theorem stitchedPacking (hr : rep c R) (hf : F.Perm (I++J))
    (h₁ : 0<I.sum) (h₂ : I.sum≤d) (h₃ : 0<J.sum) (h₄ : J.sum≤2*d+1)
    (hn : F.sum≤n) (ha : component G S A) (hb : component G S B) (hc : apart A B)
    (h0 : 0<d)
    (hz : ∀ C, component G S C → apart A C → apart B C →
      ∀ z, C z → d≤degreeIn R C z+1)
    (hp : pathOn R W P) (hs : n+card A+card B≤P.length+card S)
    (hl : 2*d+1≤P.length)
    (he : ∀ v, S v → W v → A v ∨ B v) : HasRainbowCopy c F := by
  by_cases h : n≤P.length
  · exact (Packs.fromLong (k:=P.length) ⟨P,hp,rfl⟩ (by have := perm_total hf;rw [List.sum_append] at this;omega)
      (by omega)).rainbowCopy hr
  obtain ⟨C,hC,ha',hb'⟩ := thirdPart ha hb hc (by omega)
  have ap : apart C W := by
    intro x hx hy
    rcases he _ (hC.1 _ hx) hy with hx'|hy'
    · exact ha' _ hx' hx
    exact hb' _ hy' hx
  exact groupPacking hr hf h₁ h₃ ap
    (pathSufficient (G:=R) (d:=d-1) hC.2.1.1 (by
      intro x hx;have := hz C hC ha' hb' x hx;omega))
    ⟨P,hp,rfl⟩ (by omega) (by omega)

end
end MixedForest
