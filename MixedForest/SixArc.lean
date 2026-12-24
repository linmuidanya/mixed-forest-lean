import MixedForest.Forward

/-! # Opening a six-cycle with two exterior attachments -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {C D U₀ V P Q L₀ : WalkList n}

theorem supportedPath (h : pathOn G S P) : pathOn G (verts P) P :=
  ⟨h.1,h.2.1,(fun _ h => h),h.2.2.2⟩

theorem twoPathCopies (hr : rep c G) (hp : pathOn G S P) (hq : pathOn G T Q)
    (hn : (P++Q).Nodup) (hl : F.Perm [P.length,Q.length]) : HasRainbowCopy c F := by
  have hd : apart (verts P) (verts Q) :=
    fun _ hx hy => (List.nodup_append.mp hn).2.2 _ hx _ hy rfl
  exact (((Packs.cut (supportedPath hp) (F:=[P.length]) (by simp)).append
    (Packs.cut (supportedPath hq) (F:=[Q.length]) (by simp)) hd).perm hl.symm).rainbowCopy hr

theorem twoSubpaths (h : pathOn G S (P++Q)) (hP : P≠[]) (hQ : Q≠[]) :
    pathOn G S P ∧ pathOn G S Q := by
  obtain ⟨hp,hq,-⟩ := List.nodup_append.mp h.2.1
  obtain ⟨hl,hr⟩ := linkSplit (P:=P) (Q:=Q) h.2.2.2
  exact ⟨⟨hP,hp,fun _ hv => h.2.2.1 _ (List.mem_append_left _ hv),hl⟩,
    hQ,hq,fun _ hv => h.2.2.1 _ (List.mem_append_right _ hv),hr⟩

theorem splitSpoke (hp : pathOn G S (P++a::Q)) (hz : S z) (he : adj G z a)
    (hn : z∉P++a::Q) (hP : P≠[]) (hr : rep c G)
    (hl : F.Perm [P.length,Q.length+2]) : HasRainbowCopy c F := by
  obtain ⟨h₁,h₂⟩ := twoSubpaths hp hP (by simp)
  have hz' : z∉a::Q := fun h => hn (List.mem_append_right _ h)
  have hq := pathPrepend h₂ rfl he hz hz'
  apply twoPathCopies hr h₁ hq _ hl
  apply (List.perm_middle (a:=z) (l₁:=P) (l₂:=a::Q)).symm.nodup
  exact List.nodup_cons.mpr ⟨hn,hp.2.1⟩

theorem reversedAtFirst (h : cycleOn G S (a::D)) :
    pathOn G S (a::D.reverse) := by
  cases D with
  | nil => exact (dcOpen h).1
  | cons b D =>
    have hc := dcSpin (A:=[a]) (a:=b) (B:=D) h
    have hh := pathReverse (dcOpen hc).1
    simpa [List.cons_append] using hh

theorem arcCase (hr : rep c G) (hp : pathOn G (allV n) (y::x::a::(P++b::Q)))
    (hz : z∉y::x::a::(P++b::Q)) (he : adj G z b)
    (hl : P.length+Q.length=4) (ht : Q.length=0 ∨ P.length=1 ∨ P.length=2) :
    HasRainbowCopy c [5,4] := by
  rcases ht with ht|ht
  · have hQ : Q=[] := List.eq_nil_of_length_eq_zero ht
    subst Q
    have hh := pathSnoc (P:=(y::x::a::P)++[b]) hp List.getLast?_concat (adjSym he) trivial hz
    exact (Packs.cut hh (by simp at hl;simp;omega)).rainbowCopy hr
  apply splitSpoke (P:=y::x::a::P) (Q:=Q) hp trivial he hz (by simp) hr
  rcases ht with ht|ht
  · rw [List.length_cons,List.length_cons,List.length_cons,ht,show Q.length=3 by omega]
    exact List.Perm.swap _ _ _
  rw [List.length_cons,List.length_cons,List.length_cons,ht,show Q.length=2 by omega]

theorem sixAttach (hr : rep c G) (hc : cycleOn G (allV n) C) (hl : C.length=6)
    (hx : x∉C) (hy : y∉C) (hz : z∉C) (h₁ : z≠x) (h₂ : z≠y)
    (he : adj G x y) (ha : hasRoot G (verts C) x) (hb : hasRoot G (verts C) z) :
    HasRainbowCopy c [5,4] := by
  obtain ⟨a,ha,hea⟩ := ha
  obtain ⟨b,hb,heb⟩ := hb
  obtain ⟨D,hh,heq⟩ := dcRotate hc ha
  have hl' := heq.length_eq;simp [hl] at hl'
  have path (U : WalkList n) (hu : pathOn G (allV n) (a::U)) (hv : D.Perm U) :
      pathOn G (allV n) (y::x::a::U) ∧ z∉y::x::a::U := by
    have h {z} : z∈C ↔ z∈a::U := (heq.trans (List.Perm.cons a hv)).mem_iff
    have ht := pathPrepend hu rfl hea trivial (fun h' => hx (h.mpr h'))
    exact ⟨pathPrepend ht rfl (adjSym he) trivial (fun he' => hy (h.mpr ((List.mem_cons.mp he').resolve_left (adjNe he).symm))),
      fun h' => hz (h.mpr ((List.mem_cons.mp ((List.mem_cons.mp h').resolve_left h₂)).resolve_left h₁))⟩
  obtain ⟨hp,hn⟩ := path D (dcOpen hh).1 (List.Perm.refl _)
  rcases List.mem_cons.mp (heq.mem_iff.mp hb) with rfl|hb
  · obtain ⟨hP,hD⟩ := twoSubpaths (P:=[y,x,b]) (Q:=D) hp (by simp) (by intro h;subst D;simp at hl')
    have hQ := pathSnoc hP rfl (adjSym heb) trivial (fun ht => hn (List.mem_append_left D ht))
    apply twoPathCopies hr hQ hD _ _
    · exact (List.perm_middle (a:=z) (l₁:=[y,x,b]) (l₂:=D)).symm.nodup
        (List.nodup_cons.mpr ⟨hn,hp.2.1⟩)
    · rw [show D.length=5 by omega];exact List.Perm.swap _ _ _
  obtain ⟨P,Q,hD⟩ := List.append_of_mem hb
  subst D
  simp only [List.length_append,List.length_cons] at hl'
  have hu' : P.length+Q.length=4 := by clear h₁ h₂;omega
  by_cases ht : Q.length=0 ∨ P.length=1 ∨ P.length=2
  · exact arcCase hr hp hn heb hu' ht
  obtain ⟨hu,hv⟩ := path _ (reversedAtFirst hh) (List.reverse_perm _).symm
  rw [show (P++b::Q).reverse=Q.reverse++b::P.reverse by simp] at hu hv
  have hv' : P.length=0 ∨ Q.length=1 ∨ Q.length=2 := by clear h₁ h₂;omega
  exact arcCase hr hu hv heb (by rw [List.length_reverse,List.length_reverse,Nat.add_comm];exact hu')
    (by rw [List.length_reverse,List.length_reverse];exact hv')



/-- A two-vertex tail and one further spoke suffice. There is no need to
classify all components outside the six-cycle. -/
theorem sixTailAndSpoke (hr : rep c G) (hc : connected G (allV n))
    (hd : ∀ z, 3≤deg G z) (hn : 9≤n)
    (hC : cycleOn G (allV n) C) (hl : 6≤C.length)
    (he : ¬noCross G (outside (verts C)) (outside (verts C))) :
    HasRainbowCopy c [5,4] := by
  obtain ⟨x,y,hx,hy,ha,hxy⟩ := touchingEdge hc
    (by rw [cardList hC.2.1];exact Nat.lt_of_lt_of_le (by decide : 0<6) hl) he
  by_cases h₉ : hasPath G (allV n) 9
  · exact (Packs.fromLong h₉ (by decide : 0<[5,4].sum) (by decide)).rainbowCopy hr
  have hm (u) (hu : hasRoot G (verts C) u) : pinned G (outside (verts C)) u 2 := by
    intro P hP hp
    have ht : pathTerm G (outside (verts C)) u P.length (P.getLast hP.1) :=
      ⟨P,hP,hp,List.getLast?_eq_some_getLast _,rfl⟩
    obtain ⟨Q,hQ,hL⟩ := cycleAppend hC hu ht
    exact Nat.le_of_not_gt fun h => h₉ (pathLengthDown hQ (by decide) (by omega))
  have hp : pathTerm G (outside (verts C)) x 2 y := ⟨_,path2 hx hy hxy,rfl,rfl,rfl⟩
  have hl' : C.length=6 := by
    obtain ⟨Q,hQ,hL⟩ := cycleAppend hC ha hp
    exact Nat.le_antisymm (Nat.le_of_not_gt fun h => h₉
      (pathLengthDown hQ (by decide) (by omega))) hl
  have hy' : hasRoot G (verts C) y := cardPos (S:=into G (verts C) y) (by
    have := hp.degree (hm _ ha)
    have := upperDegreeSplit G hy;have := hd y;omega)
  apply Classical.byContradiction;intro ho
  have hcl : inside (allV n) (verts (x::y::C)) := by
    refine propagate hc (T:=verts (x::y::C)) (x:=x) trivial (by simp [verts]) ?_
    intro i j hi _ _ hij
    apply Classical.byContradiction;intro h
    simp only [verts,List.mem_cons] at h hi
    have hjx : j≠x := fun ht => h (.inl ht)
    have hjy : j≠y := fun ht => h (.inr (.inl ht))
    have hj : outside (verts C) j := fun ht => h (.inr (.inr ht))
    rcases hi with rfl|rfl|hi
    · exact (by have := hm _ hy' _ (path3 hy hx hj (adjSym hxy) hij hjy.symm) rfl;exact (by decide : ¬3≤2) this)
    · exact (by have := hm _ ha _ (path3 hx hy hj hxy hij hjx.symm) rfl;exact (by decide : ¬3≤2) this)
    exact ho (sixAttach hr hC hl' hx hy hj hjx hjy hxy ha ⟨_,hi,adjSym hij⟩)
  have hh := cardMono hcl
  rw [cardAll,cardList (by simp [List.nodup_cons,adjNe hxy,show x∉C from hx,show y∉C from hy,hC.2.1])] at hh
  simp at hh;omega

end
end MixedForest
