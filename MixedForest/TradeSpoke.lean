import MixedForest.LowResidual

/-! # The residual matching and a genuine surviving spoke -/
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


theorem linkedOnSubset (hi : subgraph (induced G S) R) (hp : pathOn G S P) :
    pathOn R S P := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  intro e he
  exact hi e ⟨hp.2.2.2 _ he,hp.2.2.1 _ (pathEnds he _ (.inl rfl)),
    hp.2.2.1 _ (pathEnds he _ (.inr rfl))⟩

theorem freshLink (hr : rep c R) (ha : apart A S) (hc : 2≤contacts R A S) (a : Nat) :
    ∃ i j, A i ∧ S j ∧ adj (EvenForest.discard c R [a]) i j := by
  let G := EvenForest.discard c R [a]
  have ht := (afterSingleColor hr.1 (a:=a) (R:=G) (fun _ h => h) A S).1
  have h₀ := holesTotal R ha
  have h₁ := holesTotal G ha
  apply Classical.byContradiction;intro h
  have hh : noCross G A S := fun i j hi hj he => h ⟨i,j,hi,hj,he⟩
  have := hh.zero
  omega

theorem tradeSpoke (hr : rep c R) (ha : adj R u v) (hi : inside S (free u v))
    (hx : diffV (free u v) S x) (hy : diffV (free u v) S y) (he : adj R x y)
    (hm : ¬hasRoot R S x) (hn : ¬hasRoot R S y)
    (hs : card S=6) (hh : missing R S≤2)
    (hc : 2≤contacts R (diffV (free u v) S) S) :
    HasRainbowCopy c [2,5,3] := by
  let A := attached R (free u v) S
  let T := unionV S A
  have h₀ : inside T (free u v) := fun _ h => h.elim (hi _) (fun h => h.1.1)
  have h₁ : ¬T x := fun h => h.elim hx.2 (fun h => hm h.2)
  have h₂ : ¬T y := fun h => h.elim hy.2 (fun h => hn h.2)
  obtain ⟨H,a,hH,hp,hg⟩ := traded hr ha he h₀ hx.1 hy.1 h₁ h₂
  have hd : apart A S := fun _ h => h.1.2
  have hcs : 2≤contacts R A S := by
    rw [contacts_comm] at hc ⊢
    rw [contacts_subset (G:=R) (cutApart (free u v) S) (A:=A)
      (fun i j hi hj he => ⟨hj,i,hi,adjSym he⟩) (fun _ h => h.1)] at hc
    exact hc
  obtain ⟨i,j,hi',hj,hij⟩ := freshLink hr hd hcs a
  let G := EvenForest.discard c R [a]
  have hh' := discardLoss hr.1 S [a]
  rw [List.length_singleton] at hh'
  have hu := missingEq R S
  have ht := missingEq G S
  obtain ⟨P,hP,hj',hl⟩ := pathOrder (denseHamilton (G:=G) (S:=S) (by omega)
    (by change countIn R S≤countIn G S+1 at hh';omega)) hj (l:=6) (by decide) (by omega)
  have hv := pathPrepend (pathWiden hP (show inside S T from fun _ h => .inl h)) hj'
    hij (.inr hi') (fun h => hi'.1.2 (hP.2.2.1 _ h))
  have hT : Packs H T [2,5] := Packs.cut (linkedOnSubset hg hv) (by simp [hl])
  exact (hT.append hp (fun _ h hh => hh h)).rainbowCopy hH

end
end MixedForest
