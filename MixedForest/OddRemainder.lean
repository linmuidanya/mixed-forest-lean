import MixedForest.SlotBlocks

/-! # Packing the odd blocks around fixed entrance hubs -/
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


theorem oddFirstOrder (ho : ∀ i∈F, i%2=1)
    (hi : inside (verts Q) A) (hn : Q.Nodup)
    (hk : card A=matchingBudget F+Q.length)
    (hm : card A+F.length≤n) :
    ∃ P, (P++Q).Nodup ∧ P.length=matchingBudget F+F.length ∧ OddLayout A F P := by
  obtain ⟨D,hD,he⟩ := smallerSet (A:=outside A) (k:=F.length)
    (by have := cardOutside A;omega)
  let H := diffV A (verts Q)
  have hH : inside (verts (vertices H)) A := fun _ h => (vertexMem.mp h).1
  have h₀ : (vertices D++vertices H).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinctVertices _,distinctVertices _,?_⟩
    intro i hi j hj heq;subst j
    exact hD _ (vertexMem.mp hi) (vertexMem.mp hj).1
  have h₁ : (vertices H).length=matchingBudget F := by
    have := cardSubtract hi; rw [cardList hn] at this
    change card (diffV A (verts Q))=_;omega
  obtain ⟨P,hp,hf⟩ := oddScript ho hH h₀ he h₁
  refine ⟨P,List.nodup_append.mpr ⟨hp.nodup_iff.mpr h₀,hn,?_⟩,?_,hf⟩
  · intro i hx j hy he;subst j
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hv|hv
    · exact hD _ (vertexMem.mp hv) (hi _ hy)
    exact (vertexMem.mp hv).2 hy
  rw [hp.length_eq,List.length_append,h₁]
  change card D + matchingBudget F=_
  omega

/-- The last block has Q internal row slots. Its terminal piece P can consist
of one further hub with no slot to its right. The row test is simultaneous. -/
theorem oddRemainder (ho : ∀ i∈F, i%2=1)
    (ha : apart A B) (hi : inside (verts (Q++P)) A) (hn : (Q++P).Nodup)
    (hk : card A=matchingBudget F+(Q++P).length)
    (hm : card A+F.length≤n)
    (hd : ∀ j:Nat, 1≤j → j≤matchingBudget F+F.length+Q.length →
      holes G A B<((j+1)/2)*(card B+1-j)) :
    ∃ U f g, inside U (unionV A B) ∧ Packs G U F ∧ Following f (Q++P) ∧
      Slotting G A B (verts Q) f g ∧ apart U (usedRows A g Q) ∧ apart U (verts P) := by
  obtain ⟨L,hL,he,hl⟩ := oddFirstOrder ho hi hn hk hm
  have hv : ((L++Q)++P).Nodup := by rwa [List.append_assoc]
  obtain ⟨f,g,hf,hs⟩ := fillThrough ha hv (by rw [List.length_append,he];exact hd)
  rw [List.append_assoc] at hf
  have h₁ : inside (verts L) (verts (L++Q)) := fun _ h => List.mem_append_left _ h
  have h₂ : inside (verts Q) (verts (L++Q)) := fun _ h => List.mem_append_right _ h
  refine ⟨usedRows A g L,f,g,hs.used h₁,hl ha hf.split.1 (hs.shrink (fun _ h => h) h₁),
    hf.split.2,hs.shrink (fun _ h => h) h₂,
    hs.distinctUse ha h₁ h₂ (appendApart (List.nodup_append.mp hv).1),?_⟩
  rintro z (⟨_,hz⟩|⟨i,hi',rfl⟩) hp
  · exact appendApart hL _ hz (List.mem_append_right _ hp)
  exact ha _ (hi _ (List.mem_append_right _ hp)) (hs.2 i (h₁ _ hi')).1

theorem weaveSnoc (ha : apart A B) (hi : inside (verts (Q++[z])) A)
    (hn : (Q++[z]).Nodup) (hf : Following f (Q++[z]))
    (hs : Slotting G A B (verts Q) f g) :
    pathOn G (unionV A B) (weave g Q++[z]) := by
  have hz : A z := hi _ (List.mem_append_right _ (by simp))
  have hq : inside (verts Q) A := fun _ h => hi _ (List.mem_append_left _ h)
  by_cases hem : Q=[]
  · subst Q;exact singletonOn (.inl hz)
  obtain ⟨j,hj⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hem)
  have hh := hs.weaveOn ha (fun _ h => h) hq hf.split.1 (List.nodup_append.mp hn).1 hem
  have hg : (weave g Q).getLast?=some (g (Q.getLast hem)) := by
    have hv : ∀ U : WalkList n, ∀ a, (weave g (U++[a])).getLast?=some (g a) := by
      intro U a
      induction U with
      | nil => rfl
      | cons i U ih =>
        rw [List.cons_append,weave,List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_cons_of_ne_nil (by cases U <;> simp [weave])]
        exact ih
    exact congrArg (fun P => (weave g P).getLast?) hj |>.trans (hv _ _)
  have hf' := hf j (Q.getLast hem) z [] (by simpa using congrArg (·++[z]) hj)
  have hu := (hs.2 _ (List.getLast_mem hem)).2.2 (by rw [hf'];exact hz)
  rw [hf'] at hu
  apply pathSnoc (pathWiden hh (hs.used (fun _ h => h))) hg (adjSym hu) (.inl hz)
  intro hx
  rcases weaveMem hx with h|⟨i,h,he⟩
  · exact appendApart hn _ h (by simp [verts])
  exact ha _ hz (he ▸ (hs.2 i h).1)


theorem ordersAt (hi : A i) (hh : k+1≤card A) :
    ∃ Q : WalkList n, Q.Nodup ∧ Q.head?=some i ∧ inside (verts Q) A ∧ Q.length=k+1 := by
  obtain ⟨V,hv,hl⟩ := smallerSet (A:=without A i) (k:=k) (by have := removeOneCard hi;omega)
  refine ⟨i::vertices V,List.nodup_cons.mpr ⟨fun h => (hv _ (vertexMem.mp h)).2 rfl,
    distinctVertices _⟩,rfl,?_,by change card V+1=k+1;omega⟩
  intro j hj
  exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ hi)
    (fun h => (hv j (vertexMem.mp h)).1)

theorem oddAndEven (ho : ∀ i∈F, i%2=1) (ha : apart A B) (hi : inside (unionV A B) S)
    (hk : card A=matchingBudget F+k) (hm : card A+F.length≤n)
    (hd : ∀ j:Nat, 1≤j → j≤card A+F.length →
      holes G A B<((j+1)/2)*(card B+1-j))
    (hp : pathOn G S P) (hend : P.getLast?=some x)
    (he : apart (verts P) (unionV A B))
    (hj : k≠0 → ∃ i, A i ∧ adj G x i) :
    Packs G S ((P.length+2*k)::F) := by
  by_cases hz : k=0
  · subst k
    have hk' : card A=matchingBudget F+(([]:WalkList n)++[]).length := hk
    obtain ⟨U,_,_,hu,hf,_⟩ := oddRemainder (G:=G) ho ha
      (P:=[]) (Q:=[]) (by simp [inside,verts]) (by simp) hk' hm
      (fun j h h' => hd _ h (by simp at h';omega))
    exact packTail hp rfl hf (fun _ h h' => he _ h (hu _ h')) (fun _ h => hi _ (hu _ h))
  obtain ⟨i,hi',hxi⟩ := hj hz
  obtain ⟨Q,hQ,hQ',ht,hl⟩ := ordersAt (k:=k-1) hi' (by omega)
  obtain ⟨U,f,g,hu,hf,hf',hs,he',_⟩ := oddRemainder (G:=G) ho ha (Q:=Q) (P:=[])
    (by simpa) (by simpa) (by simp;omega) hm (fun j h h' => hd _ h (by omega))
  rw [List.append_nil] at hf'
  have h₀ := hs.weaveOn ha (fun _ h => h) ht hf' hQ (by intro h;subst Q;simp at hQ')
  have hv := hs.used (P:=Q) (fun _ h => h)
  have h₁ := joinedPath (vertexSupport hp) h₀ hend ((weaveHead g Q).trans hQ') hxi
    (fun _ h h' => he _ h (hv _ h')) hp.2.2.1 (fun _ h => hi _ (hv _ h))
  refine packTail h₁ (by rw [List.length_append,weaveLength];omega) hf ?_
    (fun _ h => hi _ (hu _ h))
  intro j hh h'
  exact (List.mem_append.mp hh).elim (fun h => he _ h (hu _ h'))
    (fun h => he' _ h' (h₀.2.2.1 _ h))


theorem bothOrders (hi : A i) (hj : A j) (hk : k+1≤card A)
    (he : k=0 ↔ i=j) :
    ∃ Q : WalkList n, (Q++[j]).Nodup ∧ (Q++[j]).head?=some i ∧
      inside (verts (Q++[j])) A ∧ Q.length=k := by
  by_cases hz : k=0
  · subst k
    refine ⟨[],by simp,by simp [he.mp rfl],?_,rfl⟩
    simpa [inside,verts] using hj
  obtain ⟨Q,hQ,hQ',ha,hl⟩ := ordersAt (k:=k-1) (A:=without A j)
    (show without A j i from ⟨hi,mt he.mpr hz⟩) (by have := removeOneCard hj;omega)
  refine ⟨Q,List.nodup_append.mpr ⟨hQ,by simp,?_⟩,by rw [List.head?_append,hQ'];rfl,?_,
    by omega⟩
  · intro a hx z hz h;subst z;exact (ha _ hx).2 (List.mem_singleton.mp hz)
  intro a hx
  rcases List.mem_append.mp hx with h|h
  · exact (ha _ h).1
  exact (List.mem_singleton.mp h).symm ▸ hj

theorem oddBetween (ho : ∀ i∈F, i%2=1) (ha : apart A B) (hi : inside (unionV A B) S)
    (hk : card A=matchingBudget F+k+1) (hm : card A+F.length≤n)
    (hd : ∀ j:Nat, 1≤j → j≤matchingBudget F+F.length+k →
      holes G A B<((j+1)/2)*(card B+1-j))
    (hp : pathOn G S P) (hend : P.getLast?=some x)
    (hc : pathOn G S C) (hstart : C.head?=some y)
    (he : apart (verts P) (unionV A B)) (he' : apart (verts C) (unionV A B))
    (h₀ : apart (verts P) (verts C))
    (hj : A i) (hj' : A j) (hij : k=0 ↔ i=j)
    (hx : adj G x i) (hy : adj G j y) :
    Packs G S ((P.length+2*k+1+C.length)::F) := by
  obtain ⟨Q,hQ,hQ',ht,hl⟩ := bothOrders hj hj' (by omega : k+1≤card A) hij
  obtain ⟨U,f,g,hu,hf,hf',hs,hv,hv'⟩ := oddRemainder (G:=G) ho ha ht hQ
    (by simp [hl];omega) hm (fun _ h h' => hd _ h (by omega))
  have h₁ := weaveSnoc ha ht hQ hf' hs
  have hd' : apart U (verts (weave g Q++[j])) := by
    intro a hh h'
    rcases List.mem_append.mp h' with h|h
    · apply hv _ hh
      exact (weaveMem h).elim (fun h => .inl ⟨ht _ (List.mem_append_left _ h),h⟩) Or.inr
    exact hv' _ hh h
  have hp' := joinedPath (vertexSupport hp) h₁ hend
    (by rw [List.head?_append,weaveHead,←List.head?_append];exact hQ') hx he hp.2.2.1 hi
  have h₂ := kpJoin hp' hc (by rw [List.getLast?_append,List.getLast?_concat];rfl)
    hstart hy (by
      intro a ha hc
      exact (List.mem_append.mp ha).elim (fun h => h₀ _ h hc)
        (fun h => he' _ hc (h₁.2.2.1 _ h)))
  refine packTail h₂ (by simp only [List.length_append,weaveLength,hl,List.length_singleton];omega)
    hf ?_ (fun _ h => hi _ (hu _ h))
  intro a hh h'
  exact (List.mem_append.mp hh).elim (fun h => (List.mem_append.mp h).elim
    (fun h => he _ h (hu _ h')) (fun h => hd' _ h' h))
    (fun h => he' _ h (hu _ h'))

end
end MixedForest
