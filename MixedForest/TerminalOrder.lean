import MixedForest.BadLinks

/-! # Putting a prescribed hub next to an end row -/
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


theorem startOdd (ha : 1≤a) (hF : ∀ i∈F, i%2=1)
    (hp : inside (verts (z::P)) A) (hd : ((i::Q)++(z::P)).Nodup)
    (hq : Q.length=F.length) (hm : (z::P).length=a+matchingBudget F) :
    ∃ L,(i::z::L).Perm ((i::Q)++(z::P)) ∧ OddLayout A ((2*a+1)::F) (i::z::L) := by
  rw [List.length_cons] at hm
  obtain ⟨U,V,rfl,hU⟩ := splitAtNumber (P:=P) (k:=a-1) (by omega)
  have hχ : ((i::z::U)++(Q++V)).Perm ((i::Q)++(z::(U++V))) := by
    simpa using (((List.perm_append_comm (l₁:=z::U) (l₂:=Q)).append_right V).cons i)
  have hn := hχ.nodup_iff.mpr hd
  have hi : inside (verts (z::U)) A :=
    fun _ h => hp _ (List.mem_append_left V (show _∈z::U from h))
  have hv : inside (verts V) A := fun _ h => hp _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  obtain ⟨L,hL,hl⟩ := oddScript hF hv (List.nodup_append.mp hn).2.1 hq
    (by rw [List.length_append] at hm;omega)
  have he := (hL.append_left (i::z::U)).trans hχ
  have ht := he.nodup_iff.mpr hd
  refine ⟨U++L,he,?_⟩
  intro B G f g haa hf hs
  change Following f ((i::z::U)++L) at hf
  obtain ⟨hf₁,hf₂⟩ := hf.split
  have h₁ : inside (verts (i::z::U)) (verts ((i::z::U)++L)) := fun _ h => List.mem_append_left _ h
  have h₂ : inside (verts L) (verts ((i::z::U)++L)) := fun _ h => List.mem_append_right _ h
  have h₃ := hs.oddOn haa h₁ hi hf₁ (List.nodup_append.mp ht).1
  rw [show 2*(z::U).length+1=2*a+1 by simp;omega] at h₃
  have h₄ := hl haa hf₂ (hs.shrink (fun _ h => h) h₂)
  exact (h₃.append h₄ (hs.distinctUse haa h₁ h₂ (appendApart ht))).mono
    (fun _ h => h.elim (useLeft (Q:=L) _) (useRight (P:=i::z::U) _))

theorem fixedOddOrder (ha : 1≤a) (ho : ∀ i∈F, i%2=1)
    (hk : card A=a+matchingBudget F) (hm : card A+F.length+1≤n) (hz : A z) :
    ∃ i P, ¬A i ∧ (i::z::P).Nodup ∧ (i::z::P).length=card A+F.length+1 ∧
      OddLayout A ((2*a+1)::F) (i::z::P) := by
  obtain ⟨D,hD,he⟩ := smallerSet (A:=outside A) (k:=F.length+1)
    (by have := cardOutside A;omega)
  have hh : (vertices D).length=F.length+1 := he
  obtain ⟨i,Q,hQ⟩ : ∃ i Q, vertices D=i::Q := by
    cases hv : vertices D with
    | nil => simp [hv] at hh
    | cons i Q => exact ⟨i,Q,rfl⟩
  rw [hQ,List.length_cons] at hh
  let P := vertices (without A z)
  have h₀ : inside (verts (z::P)) A := by
    intro x hx;rcases List.mem_cons.mp hx with rfl|hm
    · exact hz
    exact (vertexMem.mp hm).1
  have h₁ : (i::Q++(z::P)).Nodup := by
    refine List.nodup_append.mpr ⟨hQ ▸ distinctVertices _,List.nodup_cons.mpr ⟨?_,distinctVertices _⟩,?_⟩
    · intro hx;exact (vertexMem.mp hx).2 rfl
    intro x hx y hy e;subst y
    exact hD _ (vertexMem.mp (hQ.symm ▸ hx)) (h₀ _ hy)
  have h₂ : (z::P).length=card A := removeOneCard hz
  obtain ⟨L,hL,hl⟩ := startOdd ha ho h₀ h₁ (by omega) (h₂.trans hk)
  exact ⟨i,L,hD _ (vertexMem.mp (by rw [hQ];simp)),hL.nodup_iff.mpr h₁,
    by rw [hL.length_eq,List.length_append,h₂,List.length_cons];omega,hl⟩

theorem packAllOdds (ha : 1≤a) (ho : ∀ i∈F, i%2=1)
    (hk : card A=a+matchingBudget F) (hm : card A+F.length+1≤n)
    (hh : card A+F.length+4≤card B) (hab : apart A B)
    (hd : holes G A B+7≤2*card B)
    (hu : B u) (hu' : ∀ x, A x → adj G x u)
    (hv : ∀ x, A x → 2≤card (into G B x)) :
    Packs G (unionV A B) ((2*a+1)::F) := by
  obtain ⟨z,hz,hc⟩ := commonCenter hab (G:=G) (by omega) (by omega)
  obtain ⟨i,P,hi,hp,hl,hf⟩ := fixedOddOrder ha ho hk hm hz
  obtain ⟨f,hf',hd'⟩ := followingList hp
  obtain ⟨g,hg⟩ := terminalSlots hab hd' (by rw [cardList hp];omega) hd hc hu hu' hv
    (i:=i) (by simp [verts]) hi hf'.first
  exact (hf hab hf' hg).mono (hg.used (fun _ h => h))


theorem EdgeResidual.groupOdd (h : EdgeResidual c F q b η w R u v) :
    ∃ O a, (∀ i∈O, i%2=1) ∧ 1≤a ∧ O.length+1=q ∧ a+matchingBudget O=b+1 ∧
      contained F (2::(2*a+1)::O) := by
  obtain ⟨E,O,hp,_,ho,hes,hol,hmo⟩ := splitParity (F.erase 2)
  have hh := List.perm_cons_erase h.pair
  have hF := hh.trans (hp.cons 2)
  have hf := perm_parameters hh
  have h₀ := hf.1; have h₁ := hf.2.1
  rw [matchingBudget,h.budget] at h₀;rw [oddCount,h.odds] at h₁
  have := h.params
  cases O with
  | nil => simp at hol;omega
  | cons k O =>
    have hk := ho k (by simp)
    have hm := h.mixed.1 k (hF.mem_iff.mpr (by simp))
    rw [List.length_cons] at hol
    rw [matchingBudget] at hmo
    refine ⟨O,matchingBudget E+k/2,fun i hi => ho i (by simp [hi]),by omega,
      by omega,by omega,?_⟩
    let blocks := [2]::(E++[k])::(O.map fun i => [i])
    have hb : blocks.flatten=2::(E++k::O) := by
      simp [blocks,(singleBlocks O).1]
    have hc : blocks.map List.sum=2::(2*(matchingBudget E+k/2)+1)::O := by
      simp only [blocks,List.map_cons,(singleBlocks O).2]
      simp;omega
    rw [←hc];apply cutGroups;rwa [hb]

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h

theorem overBudget (hd : 2≤d) (hp : b<p) : False := by
  let A := into R (verts C) x
  let Y := diffV (free u v) A
  obtain ⟨hw,hm,hr⟩ := h.anchorPrice hd hp (A:=A) rfl (Y:=Y) rfl
  obtain ⟨g,B,hB,hg,_,hc⟩ := h.charge
  have ha : card A=b+1 := hc.marks.trans (h.oneMarkShape hd hp).1
  have hx : Y x := ⟨h.peak.1,fun hx => h.peak.2.1 hx.1⟩
  have hu : ∀ i,A i → adj R i x := fun _ hi => adjSym hi.2
  have hv : ∀ i,A i → 2≤card (into R Y i) := by
    intro i hi
    have hz : Y (f i) := ⟨h.insideC _ (h.orbit.step hi.1),
      fun ht => hc.leftGap _ ht ⟨i,hi,rfl⟩⟩
    have h₁ : into R Y i x := ⟨hx,hu i hi⟩
    have h₂ : without (into R Y i) x (f i) :=
      ⟨⟨hz,h.orbit.beside hi.1⟩,fun he => h.peak.2.1 (he ▸ h.orbit.step hi.1)⟩
    have := removeOneCard h₁;have := removeOneCard h₂;omega
  obtain ⟨O,a,hO,hl,ho,hb,hF⟩ := h.toEdgeResidual.groupOdd
  have hw' := h.width
  have hd' : apart A Y := fun _ h ha => ha.2 h
  have hp' := packAllOdds hl hO (by omega : card A=a+matchingBudget O)
    (by omega) (by omega) hd' (by omega : holes R A Y+7≤2*card Y) hx hu hv
  exact h.avoid (rainbowContain hF (packWithReserve h.res.full h.res.pair
    (List.Perm.refl _) (hp'.mono (fun j hj => hj.elim (fun h' => h.insideC j h'.1) And.left))))

theorem finishThreeFour (hq : 3≤q) (ht : 3∉F) : False := by
  rcases Nat.eq_or_lt_of_le (h.minimumContacts hq) with he|hp
  · exact h.balancedImpossible hq ht he.symm
  by_cases hd : 2≤d
  · exact h.overBudget hd hp
  exact h.noOverLast (by have := h.dimensions;omega) ht hq hp
end EdgeCycle

theorem Critical.largePair (h : Critical F n) (h₂ : 2∈F) (ht : 3∉F) :
    5≤oddCount F := by
  apply Nat.le_of_not_gt;intro hl
  obtain ⟨c,q,b,η,w,R,u,v,hf⟩ := h.longFold h₂ ht
  have := hf.count
  obtain ⟨_,_,_,_,_,_,_,_,hr⟩ := (hf.residual (by omega)).rim
  exact hr.finishThreeFour (by have := (h.edgeAtLeastThree h₂).1;omega) ht

end
end MixedForest
