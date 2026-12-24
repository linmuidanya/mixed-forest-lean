import MixedForest.TinySix

/-! # Internal and end insertions in a path -/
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

/-- The two ends facing an omitted interval must be marked whenever
they exist. Thus an empty interval is an insertion position. -/
def brackets (X : VSet n) (L R : WalkList n) : Prop :=
  (∀ v, L.getLast? = some v → X v) ∧ (∀ v, R.head? = some v → X v)

def omitSize (X : VSet n) (P : WalkList n) (k : Nat) : Prop :=
  ∃ L D R, P=L++(D++R) ∧ D.length=k ∧ brackets X L R

def payMiddle (X Y : VSet n) (P : WalkList n) : Prop :=
  ∀ L u R, P=L++(u::R) → brackets X L R → ¬Y u

variable {V M D₀ : WalkList n}

theorem bracketMove (hp : pathOn G S (P++(V++Q))) (hx : S x)
    (ho : x∉P++(V++Q)) (hb : brackets (neighbors G x) P Q) :
    pathOn G S (P++x::Q) := by
  have ht : pathOn G S (x::Q) := by
    by_cases hQ : Q=[]
    · subst Q;exact pathSingleton G hx
    exact pathPrepend (kpRight (A:=P++V) (by simpa using hp) hQ)
      (List.head?_eq_some_head hQ) (hb.2 _ (List.head?_eq_some_head hQ)) hx
      (by simp at ho;exact ho.2.2)
  by_cases hP : P=[]
  · rw [hP];exact ht
  have hm := List.getLast?_eq_some_getLast hP
  refine kpJoin (vinePrefix hp hP) ht hm rfl (adjSym (hb.1 _ hm)) ?_
  intro i hi hii
  rcases List.mem_cons.mp hii with rfl|hi'
  · exact ho (List.mem_append_left _ hi)
  exact (List.nodup_append.mp hp.2.1).2.2 i hi i (List.mem_append_right _ hi') rfl

theorem bracketEntry (hp : pathOn G S P) (hx : S x) (ho : x∉P)
    (h : omitSize (neighbors G x) P 0) :
    ∃ Q, pathOn G S Q ∧ Q.Perm (x::P) := by
  obtain ⟨M,V,Q,rfl,hv,hb⟩ := h
  have : V=[] := List.length_eq_zero_iff.mp hv
  subst V
  exact ⟨_,bracketMove hp hx ho hb,List.perm_middle⟩

theorem bracketBlock (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y∉P)
    (hn : x≠y) (hl : P.length=k) (hf : ¬Packs G S [k,2]) :
    payMiddle (neighbors G y) (neighbors G x) P := by
  intro L u R he hb hu
  subst P
  have hy' := bracketMove (V:=[u]) hp hy ho' hb
  apply hf
  have hv := path2 hx (hp.2.2.1 u (by simp [verts])) hu
  refine packsTogether hy' hv ?_ (by simpa using hl) rfl
  have hd := hp.2.1
  simp [apart,verts,List.nodup_append] at hd ho ho' ⊢
  grind

theorem noDropTwo (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y∉P)
    (hn : x≠y) (hl : P.length=k) (hf : ¬Packs G S [k,2])
    (hh : k+3≤2*hits (neighbors G x) P) : ¬omitSize (neighbors G y) P 2 := by
  rintro ⟨L,V,R,rfl,hv,hb⟩
  have ht' : ∃ i j, V=[i,j] := by
    match V with
    | [i,j] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hv
  obtain ⟨i,j,rfl⟩ := ht'
  have ht := bracketMove hp hy ho' hb
  have hn' : x∉L++y::R := by simp at ho ⊢;grind
  have hr : (L++y::R).length ≤ 2*hits (neighbors G x) (L++y::R) := by
    simp only [hitsAppend,hitCons,List.cons_append,List.nil_append,
      List.length_append,List.length_cons] at hh hl ⊢
    split at hh <;> split at hh <;> omega
  obtain ⟨D,hD,he⟩ := insertRow ht hx hn' hr
  have hν := kpRight hp (by simp)
  have hij := indexAdj hν.2.2.2 hν.2.1 (i:=0) (x:=i) (y:=j) rfl rfl
  apply hf
  refine packsTogether hD (path2 (hp.2.2.1 i (by simp [verts]))
    (hp.2.2.1 j (by simp [verts])) hij) ?_ ?_ rfl
  · intro a ha ha'
    have hm := he.mem_iff.mp ha
    have hd := hp.2.1
    simp [verts,List.nodup_append] at hm ha' hd ho ho'
    grind
  rw [he.length_eq]
  simp at hl ⊢
  omega


theorem markSplit (hh : 0<hits X P) :
    ∃ L v R, P=L++v::R ∧ hits X L=0 ∧ X v := by
  induction P with
  | nil => simp [hits] at hh
  | cons i P ih =>
    by_cases hi : X i
    · exact ⟨[],_,_,rfl,rfl,hi⟩
    rw [hitCons,ite_eq_right hi,Nat.add_zero] at hh
    obtain ⟨L,v,R,rfl,hl,hv⟩ := ih hh
    exact ⟨i::L,v,R,rfl,by rw [hitCons,hl,ite_eq_right hi],hv⟩

theorem brackets_left (hb : brackets X P Q) (h : X v) (U : WalkList n) :
    brackets X (U++v::P) Q := by
  refine ⟨?_,hb.2⟩
  intro j hj
  by_cases he : P=[]
  · simp [he] at hj;exact hj ▸ h
  apply hb.1
  rw [show U++v::P=(U++[v])++P by simp,List.getLast?_append,List.getLast?_eq_some_getLast he] at hj
  simpa [List.getLast?_eq_some_getLast he] using hj

theorem firstCharge {L : WalkList n} (h₀ : ¬omitSize X P 0) (h₂ : ¬omitSize X P 2)
    (h₁ : payMiddle X Y P) (hp : P=L++Q) (hb : brackets X [] Q) :
    2*hits Y L + 3 ≤ 3*L.length := by
  have hx : L.length≠0 := fun h => h₀ ⟨[],L,Q,hp,h,hb⟩
  have hz : L.length≠2 := fun h => h₂ ⟨[],L,Q,hp,h,hb⟩
  by_cases hl : L.length=1
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
    have hi := h₁ [] i Q hp hb
    rw [hitCons,ite_eq_right hi];simp [hits]
  have : hits Y L ≤ L.length := List.length_filter_le _ _
  omega

theorem frontCharge {P : WalkList n} (h₀ : ¬omitSize X P 0) (h₂ : ¬omitSize X P 2)
    (h₁ : payMiddle X Y P) : 4*hits X P+2*hits Y P+3≤3*P.length := by
  by_cases hh : hits X P=0
  · have := firstCharge h₀ h₂ h₁ (L:=P) (Q:=[]) (by simp) (by simp [brackets]);omega
  obtain ⟨L,v,R,hP,hl,hv⟩ := markSplit (Nat.pos_of_ne_zero hh)
  have hu := firstCharge h₀ h₂ h₁ hP (by simp [brackets,hv])
  have ht (i) (he : omitSize X R i) : omitSize X P i := by
    obtain ⟨D,W,Z,hD,hd,hb⟩ := he
    exact ⟨_,_,_,by rw [hP,hD];simp,hd,brackets_left hb hv L⟩
  have hr : payMiddle X Y R := by
    intro D x Z he hb
    exact h₁ _ x Z (by rw [hP,he];simp) (brackets_left hb hv L)
  have he := frontCharge (P:=R) (fun hi => h₀ (ht 0 hi)) (fun hi => h₂ (ht 2 hi)) hr
  rw [hP,hitsAppend,hitsAppend,hitCons,hitCons,hl,ite_eq_left hv,
    List.length_append,List.length_cons]
  split <;> omega
termination_by P.length
decreasing_by simp [hP];omega


theorem noLightEntry (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y∉P)
    (hn : x≠y) (hl : P.length=k) (hf : ¬Packs G S [k,2])
    (hh : k<2*hits (neighbors G x) P) : ¬omitSize (neighbors G y) P 0 := by
  intro h
  obtain ⟨V,hv,he⟩ := bracketEntry hp hy ho' h
  have hd := he.length_eq
  rw [List.length_cons] at hd
  have hc : hits (neighbors G x) V=hits (neighbors G x) (y::P) := (he.filter _).length_eq
  rw [hitCons] at hc
  have hn' : x∉V := fun hi => ho ((List.mem_cons.mp (he.mem_iff.mp hi)).resolve_left hn)
  obtain ⟨B,hB,hb⟩ := insertRow hv hx hn' (by omega)
  apply hf;apply Packs.cut hB
  rw [hb.length_eq,List.length_cons]
  simp;omega

/-- Insert one row and apply the single-fold test to the other one. -/
theorem oddEntryLoss (_hp : pathOn G S P) (hx : S x) (_hy : S y) (ho : x ∉ P) (_ho' : y∉P)
    (hn : x≠y) (hl : P.length=2*t+1) (ht : 1≤t) (hf : ¬Packs G S [2*t+1,2])
    (hh : t≤hits (neighbors G x) P) (he : ∃ V, pathOn G S V ∧ V.Perm (y::P)) : False := by
  obtain ⟨V,hv,hπ⟩ := he
  have hd := hπ.length_eq
  rw [List.length_cons] at hd
  have hc : hits (neighbors G x) V=hits (neighbors G x) (y::P) := (hπ.filter _).length_eq
  rw [hitCons] at hc
  have hn' : x∉V := fun hi => ho ((List.mem_cons.mp (hπ.mem_iff.mp hi)).resolve_left hn)
  have := localGuard hx hv ht (by omega) hn' hf
  omega

theorem ordinaryWeights (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y∉P)
    (hn : x≠y) (hl : P.length=k) (hk : 2≤k) (hf : ¬Packs G S [k,2])
    (hh : k/2 < hits (neighbors G x) P) :
    hits (neighbors G x) P + 2*hits (neighbors G y) P ≤ 3*(k/2) := by
  by_cases he : k+3 ≤ 2*hits (neighbors G x) P
  · have := frontCharge (noLightEntry hp hx hy ho ho' hn hl hf (by omega))
      (noDropTwo hp hx hy ho ho' hn hl hf he) (bracketBlock hp hx hy ho ho' hn hl hf)
    omega
  by_cases ho'' : k=2*(k/2)
  · have := boundedSecond hp (m:=k/2) (by omega) hx hy ho ho' hn hh (by rwa [←ho''])
    omega
  have hd : hits (neighbors G y) P < k/2 := by
    apply Nat.lt_of_not_ge
    intro h
    exact oddEntryLoss hp hy hx ho' ho hn.symm (t:=k/2) (by omega) (by omega)
      (by rwa [←show k=2*(k/2)+1 by omega]) h (insertRow hp hx ho (by omega))
  omega

end
end MixedForest
