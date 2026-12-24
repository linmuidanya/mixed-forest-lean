import MixedForest.DonorFrame

/-! # An injective charge for Swaps out of packed triples -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Q : VSet n}

theorem startingFrame (h₁ : Tiles G Q [4]) (h₂ : Tiles G B (threes k))
    (hh : apart Q B) (hf : ¬Packs G (allV n) (shortOrders (k+1))) :
    Frame G Q B (outside (unionV Q B)) k 0 := by
  refine ⟨h₁,h₂,hh,fun _ h h' => h' (.inl h),fun _ h h' => h' (.inr h),?_,hf⟩
  intro x y _ _
  exact ⟨[],⟨rfl,by simp⟩,fun _ h => by simp [verts] at h,by simp⟩

structure BestFold (G : Graph n) (Q B : VSet n) (k : Nat) : Prop
    extends Frame G Q B (outside (unionV Q B)) k 0 where
  best : ∀ B', Tiles G B' (threes k) → apart Q B' →
    countIn G (unionV Q B) ≤ countIn G (unionV Q B')

theorem chooseBestFold (hr : HasRainbowCopy c (4::threes k))
    (hn : ¬HasRainbowCopy c (shortOrders (k+1))) :
    ∃ G Q B, rep c G ∧ BestFold G Q B k := by
  obtain ⟨G,S,hG,hh⟩ := tilesByCopy hr
  obtain ⟨P,hP,hL,ht⟩ := hh.rest (by decide)
  have hp := Tiles.ofPath hP
  rw [hL] at hp
  let Q := verts P
  let f := fun i => ∃ B, Tiles G B (threes k) ∧ apart Q B ∧ countIn G (unionV Q B)=i
  obtain ⟨_,⟨B,hB,ha,rfl⟩,hb⟩ := natMinimum f ⟨_,_,ht,cutApart S Q,rfl⟩
  exact ⟨G,Q,B,hG,startingFrame hp hB ha (fun h => hn (h.rainbowCopy hG)),
    fun B' ht' ha' => hb _ ⟨B',ht',ha',rfl⟩⟩

theorem BestFold.measure (h : BestFold G Q B k) :
    card Q=4 ∧ card B=3*k ∧ card (unionV Q B)=3*k+4 := by
  have h1 : card Q=4 := h.four.2.symm
  have h2 := h.rest.2.symm
  rw [threesSum] at h2
  exact ⟨h1,h2,by rw [partCardSplit h.sep (show ∀ i, unionV Q B i ↔ Q i ∨ B i from fun _ => Iff.rfl)]
                  omega⟩

theorem swapCharge (G : Graph n) (hx : S x) (hy : T y) (h : without S x = without T y)
    (hS : noCross G (outside S) (outside S)) (hT : noCross G (outside T) (outside T))
    (hb : countIn G S ≤ countIn G T) :
    deg G x ≤ deg G y := by
  have h₁ := countStep (R:=G) hx
  have h₂ := countStep (R:=G) hy
  rw [h,hS.insideZero] at h₁
  rw [hT.insideZero] at h₂
  omega

/-- Vertices exposed by reseating one row lose all four possible
incidences to the folded path. -/
def exposedLow (G : Graph n) (Q S : VSet n) : VSet n :=
  fun v => (∀ z, Q z → ¬adj G v z) ∧ degreeIn G S v + 1 ≤ contacts G (outside S) S

theorem BestFold.exchange (h : BestFold G Q B (k+1)) (hm : ∀ z, 0 < deg G z)
    (hn : card (unionV Q B)+2 ≤ n)
    (ht : memberTriple G B (k+1) a b z)
    (hx : outside (unionV Q B) x)
    (hv : verts [a,b,z] v) (hw : pathOn G (allV n) [u,p,q])
    (hr : ∀ i, verts [u,p,q] i ↔ i=x ∨ (verts [a,b,z] i ∧ i ≠ v)) :
    exposedLow G Q (unionV Q B) v := by
  let D := diffV B (verts [a,b,z])
  let B' := unionV (verts [u,p,q]) D
  let S := unionV Q B
  let S' := unionV Q B'
  have hi := ht.1.2.2.1
  have he : apart (verts [u,p,q]) D := by
    intro i h₁ h₂
    rcases (hr i).mp h₁ with rfl|h₁
    · exact hx (.inr h₂.1)
    exact h₂.2 h₁.1
  have hh : apart Q B' := by
    intro i h₁ h₂
    rcases h₂ with h'|h'
    · rcases (hr i).mp h' with rfl|h'
      · exact hx (.inl h₁)
      exact h.sep _ h₁ (hi _ h'.1)
    exact h.sep _ h₁ h'.1
  have hB : Tiles G B' (threes (k+1)) :=
    (Tiles.ofPath hw).plus ht.2 he
  have h' := startingFrame h.four hB hh h.blocked
  have h₁ : S v := .inr (hi v hv)
  have h₂ : S' x := .inr (.inl ((hr x).mpr (.inl rfl)))
  have hq : ¬Q v := fun hq => h.sep _ hq (hi _ hv)
  have hv' : outside S' v := by
    have hxv : x≠v := fun e => hx (e.symm ▸ h₁)
    intro h
    rcases h with h|h|h
    · exact hq h
    · exact ((hr v).mp h).elim hxv.symm (fun h' => h'.2 rfl)
    exact h.2 hv
  have hd : without S v=without S' x := by
    funext i;apply propext
    have h0 := hi i
    have hr' := hr i
    unfold S S' B' D without unionV diffV
    unfold outside unionV at hx
    grind
  have hp := swapCharge G h₁ h₂ hd h.sealed h'.sealed (h.best _ hB hh)
  have hvd := contactsVertexBound hx h.sealed hm hn
  have hu := upperDegreeSplit G (S:=outside S) (a:=v) (fun ht => ht h₁)
  rw [outsideOutside] at hu
  exact ⟨fun _ hq => h'.offFour _ _ hv' hq,by unfold S at *;omega⟩

end
end MixedForest
