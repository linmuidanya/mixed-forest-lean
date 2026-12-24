import MixedForest.EdgeCycle

/-! # Rooted tails after deleting a genuine pair -/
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


def attached (G : Graph n) (T S : VSet n) : VSet n :=
  fun v => diffV T S v ∧ hasRoot G S v

theorem appendToCycle (hc : cycleOn G S C) (hr : hasRoot G (verts C) x)
    (hp : pathTerm G (diffV S (verts C)) x k y) :
    hasPath G S (C.length+k) := by
  obtain ⟨a,ha,he⟩ := hr
  obtain ⟨D,hD,hp'⟩ := dcRotate hc ha
  obtain ⟨P,hP,hhd,_,rfl⟩ := hp
  have hv := pathReverse (dcOpen hD).1
  have hq := kpJoin hv (pathWiden hP (diff_in _ _)) (by simp) hhd (adjSym he) (by
    intro v hv hP';exact (hP.2.2.1 _ hP').2 (hp'.mem_iff.mpr (List.mem_reverse.mp hv)))
  exact ⟨_,hq,by rw [List.length_append,List.length_reverse,hp'.length_eq]⟩

structure LowTail (G : Graph n) (T S : VSet n) : Prop where
  inner : inside S T
  shallow : ∀ x y z, attached G T S x → diffV T S y → diffV T S z →
    adj G x y → adj G y z → z=x

namespace LowTail
variable (h : LowTail G T S)
include h
theorem matching : OneNeighbor G (attached G T S) :=
  fun _ _ _ hx hy hz he hf => (h.shallow _ _ _ hy hx.1 hz.1 (adjSym he) hf).symm

theorem drop (hc : component G T U) (hi : inside S U) (hn : 0<card S) :
    countIn G U + card S + card (attached G T S) ≤
      countIn G S + contacts G (attached G T S) S + countIn G (attached G T S)+card U := by
  let A := attached G T S
  let V := unionV S A
  let L := diffV U V
  have hs : inside A U := by
    rintro i ⟨hz,j,hj,he⟩
    exact hc.2.2 j i (hi j hj) hz.1 (adjSym he)
  have ht : inside V U := fun v h => h.elim (hi _) (hs _)
  have hd : apart S A := fun _ hi hu => hu.1.2 hi
  have he : card V=card S+card A := sizeDisjoint hd
  have hh := cardSubtract ht
  have hm : inside L U := diff_in _ _
  have full : ∀ v, U v → V v ∨ ∃ i, A i ∧ adj G i v := by
    obtain ⟨z,hz⟩ := cardPos hn
    refine propagate hc.2.1 (hi _ hz) (T:=fun v => V v ∨ ∃ i, A i ∧ adj G i v)
      (.inl (.inl hz)) ?_
    intro i j hu hu₁ hu₂ ha
    by_cases hj : S j
    · exact .inl (.inl hj)
    have hv : diffV T S j := ⟨hc.1 _ hu₂,hj⟩
    rcases hu with (hu|hu)|⟨a,hv',hh'⟩
    · exact .inl (.inr ⟨hv,i,hu,adjSym ha⟩)
    · exact .inr ⟨i,hu,ha⟩
    by_cases h' : S i
    · exact .inl (.inr ⟨hv,i,h',adjSym ha⟩)
    rw [h.shallow a i j hv' ⟨hc.1 _ hu₁,h'⟩ hv hh' ha]
    exact .inl (.inr hv')
  have h₁ := lowCharge (G:=G) (k:=1) hm (by
    intro x hx
    have hv : diffV T S x := ⟨hc.1 _ hx.1,fun h' => hx.2 (.inl h')⟩
    obtain ⟨i,ha,hi'⟩ := (full x hx.1).resolve_left hx.2
    have hg : inside (into G U x) (verts [i]) := by
      intro y hy
      have hy' : ¬S y := fun h' => hx.2 (.inr ⟨hv,y,h',hy.2⟩)
      exact List.mem_singleton.mpr (h.shallow i x y ha hv ⟨hc.1 _ hy.1,hy'⟩ hi' hy.2)
    rw [←intoEq G hx.1]
    exact Nat.le_trans (cardMono hg) (by rw [cardList (by simp)];simp))
  rw [show diffV U L=V from by
    funext v;apply propext;change (U v ∧ ¬(U v ∧ ¬V v)) ↔ V v
    have := ht v;grind] at h₁
  have h₂ := splitRect G (show inside S V from fun _ hx => .inl hx)
  rw [show diffV V S=A from by
    funext v;apply propext;change ((S v ∨ A v) ∧ ¬S v) ↔ A v
    have := hd v;grind,contacts_comm] at h₂
  change card V+card L=card U at hh
  change countIn G U+card S+card A≤countIn G S+contacts G A S+countIn G A+card U
  omega
end LowTail

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem tail (hi : attached R (free u v) (verts C) i)
    (hp : pathTerm R (diffV (free u v) (verts C)) i k j) : k≤d := by
  have := h.dimensions
  apply Nat.le_of_not_lt;intro hl
  obtain ⟨_,hh,hl'⟩ := appendToCycle h.orbit.best.1 hi.2 hp
  exact h.toEdgeResidual.avoidsPath
    (pathLengthDown hh (by omega) (by omega))

theorem noTwo (hd : d=1) (hi : attached R (free u v) (verts C) i)
    (hj : diffV (free u v) (verts C) j) (he : adj R i j) : False := by
  have := h.tail hi (k:=2) (j:=j) ⟨_,path2 hi.1 hj he,rfl,rfl,rfl⟩
  omega

theorem lowTail (hd : d≤2) : LowTail R (free u v) (verts C) := by
  refine ⟨h.insideC,?_⟩
  intro i j z hi hj hz he hf
  apply Classical.byContradiction;intro hn
  have := h.tail hi (k:=3) (j:=z) ⟨_,path3 hi.1 hj hz he hf (Ne.symm hn),rfl,rfl,rfl⟩
  omega

theorem paired (hi : diffV (free u v) (verts C) i)
    (hj : diffV (free u v) (verts C) j) (he : adj R i j) :
    3*(card (into R (verts C) i)+card (into R (verts C) j))≤2*(2*b+s) := by
  have := h.dimensions
  have ht := (h.orbit.tailLengths (by omega)
    (path2 hi.1 hj.1 he)
    (by intro a ha;change a∈[i,j] at ha;simp at ha;rcases ha with rfl|rfl
        · exact hi.2
        · exact hj.2)
    rfl rfl (by simp)).1
  rwa [h.len] at ht
end EdgeCycle


namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

/-- The exterior splits into a matching of attached rows (isolated if d=1),
unattached leaves, and whole components separated from the cycle. -/
theorem layers (hd : d≤2) (A : VSet n)
    (hA : A=attached R (free u v) (verts C)) :
    ∃ l z e : Nat, card A+l+z=w+d ∧
      E≤contacts R A (verts C)+countIn R A+l+e ∧
      (z=0 ∧ e=0 ∨ 0<z ∧ 2*e+(d+2)≤(d+2)*z ∧
        UsesColors c≤countIn R (free u v)+2*(d+2)+1) ∧
      (d=1 → l=0) := by
  subst A
  have hs := h.dimensions
  have hl := h.toEdgeResidual.params
  obtain ⟨U,hu,hi⟩ := partContaining h.orbit.best.1
  obtain ⟨h₀,h₁⟩ := componentSplit hu
  let A := attached R (free u v) (verts C)
  have ha : inside A U := by
    rintro i ⟨hz,j,hj,he⟩
    exact hu.2.2 j i (hi j hj) hz.1 (adjSym he)
  have hb := cardMono (show inside (unionV (verts C) A) U from
    fun i hv => hv.elim (hi _) (ha _))
  have hc := sizeDisjoint (show apart (verts C) A from fun _ hi h => h.1.2 hi)
  rw [hc] at hb
  refine ⟨card U-(card (verts C)+card A),card (diffV (free u v) U),
    countIn R (diffV (free u v) U),?_,?_,?_,?_⟩
  · unfold A at *;omega
  · have he := splitRect R h.insideC
    rw [contacts_comm] at he
    have hx := h.exterior
    have := (h.lowTail hd).drop hu hi (by omega)
    unfold A at *;omega
  · by_cases hZ : 0<card (diffV (free u v) U)
    · have hm := componentExterior h.res (by omega) h.avoid h.orbit.best.1 hu hi (by omega) hZ
      rw [show F.sum-1-C.length=d+2 by omega] at hm
      refine .inr ⟨hZ,hm,meanPrice h.res.toReserved (diff_in _ _) ?_ (by omega : 2*countIn R
        (diffV (free u v) U)<(d+2)*card (diffV (free u v) U)) (by omega)⟩
      exact fun i j hx _ hy he => ⟨hy,fun ht => hx.2 (hu.2.2 j i ht hx.1 (adjSym he))⟩
    exact .inl ⟨by omega,emptyCount R (by omega)⟩
  intro hd
  obtain ⟨i,hi'⟩ := cardPos (show 0<card (verts C) by omega)
  have hm : inside U (unionV (verts C) A) := by
    refine propagate hu.2.1 (hi _ hi') (.inl hi') ?_
    intro i j hv _ hj he
    by_cases h' : verts C j
    · exact .inl h'
    rcases hv with hv|hv
    · exact .inr ⟨⟨hu.1 j hj,h'⟩,i,hv,adjSym he⟩
    exact False.elim (h.noTwo hd hv ⟨hu.1 j hj,h'⟩ he)
  have := cardMono hm
  omega

theorem pairCost (hd : d≤2) (A : VSet n) (hA : A=attached R (free u v) (verts C))
    (hp : 2*p≤k)
    (hh : d=2 → 4*b+2*s<3*k ∨ 2*p+1≤k) :
    2*(contacts R A (verts C)+countIn R A)≤k*card A := by
  subst A
  apply matchPrice (h.lowTail hd).matching (fun _ hi => hi.1.2)
  · intro i hi; have := h.cap hi.1;omega
  intro i j hi hj he
  have := h.cap hi.1;have := h.cap hj.1
  have := h.paired hi.1 hj.1 he
  have hd' : d=2 := by
    have := h.dimensions
    apply Classical.byContradiction;intro hh
    exact h.noTwo (by omega) hi hj.1 he
  specialize hh hd'
  omega

theorem pay (hd : d≤2) (hk : d+2≤k) (hp : 2*p≤k)
    (hh : d=2 → 4*b+2*s<3*k ∨ 2*p+1≤k) :
    2*E≤k*(w+d) ∧ (2*E=k*(w+d) → 2<k → card (attached R (free u v) (verts C))=w+d ∧
      E=contacts R (attached R (free u v) (verts C)) (verts C)+countIn R (attached R (free u v) (verts C))) := by
  obtain ⟨l,z,e,hm,he,hz,_⟩ := h.layers hd _ rfl
  have hh := h.pairCost hd _ rfl hp hh
  have hy := Nat.mul_le_mul_right z hk
  have hu := Nat.mul_le_mul_right l (show 2≤k by omega)
  have hx := congrArg (k*·) hm
  rw [Nat.mul_add,Nat.mul_add] at hx
  constructor
  · omega
  intro ha hb
  have hs := Nat.mul_le_mul_right l (show 3≤k by omega)
  have hl : l=0 ∧ z=0 ∧ e=0 := by omega
  simp [hl.1,hl.2.1] at hx
  omega

theorem sparsePrice (hd : d≤2) (hp : p≤1) :
    (d=1 → 2*E≤3*w) ∧ (d=2 → E≤2*(w+1)) := by
  have hs := h.dimensions
  have hx := h.toEdgeResidual.params
  obtain ⟨l,z,e,hm,he,hz,hl⟩ := h.layers hd _ rfl
  constructor
  · intro h₁;specialize hl h₁
    have hh := h.pairCost hd _ rfl (k:=2) (by omega) (by omega)
    rw [h₁] at hz
    omega
  intro h₂
  have hh := h.pairCost hd _ rfl (k:=3) (by omega) (by omega)
  rw [h₂] at hz
  omega
end EdgeCycle

end
end MixedForest
