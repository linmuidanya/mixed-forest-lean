import MixedForest.FewTriples

/-! # Counting replaceable middles against one fixed insertion -/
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


variable {V M R₀ D₀ : WalkList n}

/-- Every empty or two-vertex omission straddles the same cut. -/
def straddles (X : VSet n) (P : WalkList n) (e : Nat) : Prop :=
  ∀ L V R, P=L++(V++R) → brackets X L R → V.length=0 ∨ V.length=2 →
    L.length≤e ∧ e≤L.length+V.length

theorem gapAtLeft (h : payMiddle X (fun v => ¬Y v) P)
    (hp : P=M++Q) (hb : brackets X [] Q) (hl : M.length=1) : 1≤hits Y M := by
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
  have hi := not_not.mp (h [] i Q hp hb)
  rw [hitCons,ite_eq_left hi];omega

theorem middleSuffix (h : payMiddle X Y P)
    (he : P=M++v::Q) (hv : X v) : payMiddle X Y Q :=
  fun L i Z hl hb => h _ i Z (by rw [he,hl];simp) (brackets_left hb hv M)

theorem gapSuffix (he : P=M++v::Q) (hv : X v)
    (ho : ¬omitSize X P k) : ¬omitSize X Q k := by
  rintro ⟨L,V,Z,hl,hd,hb⟩
  exact ho ⟨_,_,_,by rw [he,hl];simp,hd,brackets_left hb hv M⟩

theorem gapBalance {P : WalkList n} (h : payMiddle X (fun v => ¬Y v) P)
    (h₀ : ¬omitSize X P 0) :
    3*hits X P+2≤P.length+hits Y P ∧
    (¬omitSize X P 2 → 4*hits X P+3≤P.length+2*hits Y P) := by
  have hc (M Q : WalkList n) (he : P=M++Q) (hb : brackets X [] Q) :
      2≤M.length+hits Y M ∧ (¬omitSize X P 2 → 3≤M.length+2*hits Y M) := by
    have : M.length≠0 := fun h' => h₀ ⟨[],M,Q,he,h',hb⟩
    have := gapAtLeft h he hb
    refine ⟨by omega,?_⟩
    intro h₂
    have : M.length≠2 := fun h' => h₂ ⟨[],M,Q,he,h',hb⟩
    omega
  by_cases hh : hits X P=0
  · rw [hh]
    simpa using hc P [] (by simp) (by simp [brackets])
  obtain ⟨M,v,Q,he,hm,hv⟩ := markSplit (Nat.pos_of_ne_zero hh)
  obtain ⟨hl,hr⟩ := hc M (v::Q) he (by simp [brackets,hv])
  obtain ⟨hs,ht⟩ := gapBalance (middleSuffix h he hv) (gapSuffix he hv h₀)
  have hf (hu : ¬omitSize X P 2) := ht (gapSuffix he hv hu)
  rw [he,hitsAppend,hitsAppend,hitCons,hitCons,hm,ite_eq_left hv,
    List.length_append,List.length_cons]
  exact ⟨by omega,fun hu => by have := hr (he.symm ▸ hu);have := hf (he.symm ▸ hu);omega⟩
termination_by P.length
decreasing_by simp [he];omega

theorem sharedBalance {P : WalkList n} {e : Nat}
    (h : payMiddle X (fun v => ¬Y v) P) (hc : straddles X P e) :
    4*hits X P≤P.length+2*hits Y P ∧
    (¬omitSize X P 0 → 4*hits X P+2≤P.length+2*hits Y P) := by
  by_cases hh : hits X P=0
  · rw [hh]
    refine ⟨by omega,fun h₀ => ?_⟩
    have := (gapBalance h h₀).1;omega
  obtain ⟨M,v,Q,he,hm,hv⟩ := markSplit (Nat.pos_of_ne_zero hh)
  have hb : brackets X [] (v::Q) := by simp [brackets,hv]
  have hu := middleSuffix h he hv
  have hi := gapAtLeft h he hb
  have hw : (M.length=0 ∨ M.length=2) → e≤M.length :=
    fun hh => by simpa using (hc [] M _ he hb hh).2
  have hz (L V Z : WalkList n) (hl : Q=L++(V++Z)) (hb' : brackets X L Z)
      (hd : V.length=0 ∨ V.length=2) :=
    hc _ _ _ (by rw [he,hl];simp) (brackets_left hb' hv M) hd
  have hn (ht : ¬omitSize X P 0) : M.length≠0 := fun h' => ht ⟨[],M,_,he,h',hb⟩
  rw [he,hitsAppend,hitsAppend,hitCons,hitCons,hm,ite_eq_left hv,
    List.length_append,List.length_cons]
  by_cases hm' : e≤M.length
  · have hq (k) (hk : k=0 ∨ k=2) : ¬omitSize X Q k := by
      rintro ⟨L,V,Z,hl,hd,hb'⟩
      have := (hz L V Z hl hb' (by omega)).1
      simp at this;omega
    have := (gapBalance hu (hq 0 (.inl rfl))).2 (hq 2 (.inr rfl))
    exact ⟨by omega,fun ht => by have := hn (he.symm ▸ ht);omega⟩
  have hq : straddles X Q (e-M.length-1) := by
    intro L V Z hl hb' hd
    have := hz L V Z hl hb' hd
    simp at this;omega
  obtain ⟨hs,ht⟩ := sharedBalance hu hq
  refine ⟨by omega,fun hw' => ?_⟩
  have := ht (gapSuffix he hv (he.symm ▸ hw'))
  omega
termination_by P.length
decreasing_by simp [he];omega


theorem entryRemains {L₁ : WalkList n} (he : P=L₁++R₀) (hh : P=M++(V++D₀))
    (ht : brackets X L₁ R₀) (ho : ¬(L₁.length≤M.length+V.length ∧ M.length≤L₁.length))
    (y : Fin n) : omitSize X (M++y::D₀) 0 := by
  by_cases hl : L₁.length<M.length
  · rcases List.append_eq_append_iff.mp (he.symm.trans hh) with
      ⟨U,rfl,rfl⟩|⟨U,rfl,_⟩
    · have hu : U≠[] := by intro h;rw [h] at hl;simp at hl
      refine ⟨L₁,[],U++y::D₀,by simp,rfl,ht.1,?_⟩
      intro i hi;apply ht.2
      rw [List.head?_append,List.head?_eq_some_head hu] at hi ⊢
      exact hi
    simp at hl;omega
  have he' : (M++V)++D₀=L₁++R₀ := by simpa using hh.symm.trans he
  rcases List.append_eq_append_iff.mp he' with ⟨U,rfl,rfl⟩|⟨U,hu,_⟩
  · have hn : U≠[] := by intro h;rw [h] at ho;simp at ho
    refine ⟨(M++[y])++U,[],R₀,by simp,rfl,?_,ht.2⟩
    intro i hi;apply ht.1
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hn] at hi ⊢
    exact hi
  have := congrArg List.length hu
  simp at this;omega

theorem anchorCut (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y∉P)
    (hn : x≠y) (hl : P.length=k) (hf : ¬Packs G S [k,2])
    (h : omitSize (neighbors G x) P 0) :
    ∃ e, straddles (neighbors G y) P e := by
  obtain ⟨L,T,Z,hl',hL,hb⟩ := h
  have : T=[] := List.length_eq_zero_iff.mp hL
  subst T
  refine ⟨L.length,?_⟩
  intro M V U he hb' hd
  apply Classical.byContradiction;intro hh
  have h' := entryRemains hl' he hb (by omega) y
  clear hl' hh
  subst P
  have ht := bracketMove hp hy ho' hb'
  obtain ⟨D,hD,he⟩ := bracketEntry ht hx (by simp at ho ⊢;grind) h'
  have hi := he.length_eq
  apply hf
  rcases hd with hd|hd
  · apply Packs.cut hD
    simp at hl hi ⊢;omega
  have hne : V≠[] := by intro h;rw [h] at hd;contradiction
  have hv := vinePrefix (kpRight hp (by simp [hne])) hne
  refine packsTogether hD hv ?_ (by simp at hl hi ⊢;omega) hd
  intro i hi hj
  have hm := he.mem_iff.mp hi
  have hd := hp.2.1
  simp [verts,List.nodup_append] at hm hj hd ho ho'
  grind


theorem foldedGaps (hp : pathOn G S P) (hx : S x) (ho : x∉P)
    (hl : P.length=k+1) (hf : ¬Packs G S [k,2]) :
    ¬omitSize (neighbors G x) P 0 ∧ ¬omitSize (neighbors G x) P 2 := by
  constructor
  · intro hi
    obtain ⟨U,hu,he⟩ := bracketEntry hp hx ho hi
    apply hf
    apply Packs.cut hu
    simp [he.length_eq,hl]
  rintro ⟨M,V,U,rfl,hd,hb⟩
  have ht := bracketMove hp hx ho hb
  have hne : V≠[] := by intro h;rw [h] at hd;contradiction
  have hv := vinePrefix (kpRight hp (by simp [hne])) hne
  apply hf
  refine packsTogether ht hv ?_ (by simp at hl ⊢;omega) hd
  intro i hi hj
  have h := hp.2.1
  simp [verts,List.nodup_append] at hi hj h ho
  grind

theorem highInsertion {P : WalkList n} (hp : P.length<2*hits X P) :
    omitSize X P 0 := by
  apply Classical.byContradiction;intro h
  by_cases hh : hits X P=0
  · omega
  obtain ⟨M,v,Q,he,hm,hv⟩ := markSplit (Nat.pos_of_ne_zero hh)
  have hn : M.length≠0 := fun hi =>
    h ⟨[],M,v::Q,he,hi,by simp [brackets,hv]⟩
  have hr := gapSuffix he hv h
  by_cases hq : 2*hits X Q≤Q.length
  · rw [he,List.length_append,List.length_cons,hitsAppend,hitCons,ite_eq_left hv,hm] at hp
    omega
  exact hr (highInsertion (P:=Q) (by omega))
termination_by P.length
decreasing_by simp [he];omega

end
end MixedForest
