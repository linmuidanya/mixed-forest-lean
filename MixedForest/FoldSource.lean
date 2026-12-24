import MixedForest.OrdinaryTwo

/-! # One actual edge folded into a distinguished odd path -/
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


/-- Even in the presence of other edges, the single fold has no larger
threshold. It has one fewer vertex, the same budget, and the same flag. -/
theorem oneFoldOrder (h : F.Perm (2::(2*a+1)::J)) (hn : F.sum<n) :
    mixedValue n ((2*a+2)::J)≤mixedValue n F := by
  have hs := perm_total h
  rw [List.sum_cons,List.sum_cons] at hs
  obtain ⟨hm,_,he⟩ := perm_parameters h
  simp only [matchingBudget,evenCount] at hm he
  have h₂ : F.contains 2=true := List.contains_iff_mem.mpr (h.mem_iff.mpr (by simp))
  rw [mixedValue_general (.inr hn),
    mixedValue_general (.inr (show ((2*a+2)::J).sum<n by rw [List.sum_cons];omega)),h₂,ite_eq_left rfl]
  have hq : matchingBudget ((2*a+2)::J)=matchingBudget F := by rw [matchingBudget];omega
  have hf : evenCount ((2*a+2)::J)=evenCount F := by rw [evenCount];omega
  rw [hq,hf,List.sum_cons]
  have := chooseMonotone (show (2*a+2+J.sum)-2-(if ((2*a+2)::J).contains 2 then 1 else 0)≤
    F.sum-2-1 by split <;> omega)
  omega

theorem oneFoldList (h : IsMixed F) (hq : 2≤oddCount F)
    (he : F.Perm (2::(2*a+1)::J)) :
    IsMixed ((2*a+2)::J) ∧ oddCount ((2*a+2)::J)+1=oddCount F := by
  have ht := (perm_parameters he).2.1
  rw [oddCount,oddCount] at ht
  obtain ⟨z,hz,hz'⟩ := count_odd_pos.mp (show 0<oddCount J by omega)
  refine ⟨⟨?_,⟨z,List.mem_cons_of_mem _ hz,hz'⟩,⟨_,List.mem_cons_self,by omega⟩⟩,
    by rw [oddCount];omega⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · omega
  exact h.1 i (he.mem_iff.mpr (by simp [hi]))

theorem foldedCopy (h : F.Perm (2::(2*a+1)::J)) (hn : F.sum<n)
    (hf : antiRamsey n ((2*a+2)::J)=mixedValue n ((2*a+2)::J))
    (hc : mixedValue n F<UsesColors c) : HasRainbowCopy c ((2*a+2)::J) := by
  apply Classical.byContradiction;intro he
  have := arBound.mp (Nat.le_of_eq hf) c he
  have := oneFoldOrder h hn;omega

/-- The same representative contains every block. A swap elsewhere cannot
create a usable extra edge among rows currently outside the support. -/
structure SingleFold (c : Coloring n) (G : Graph n) (W A B : VSet n) (a : Nat)
    (J : List Nat) : Prop where
  full : rep c G
  folded : Tiles G A [2*a+2]
  others : Tiles G B J
  split : apart A B
  rows : W=outside (unionV A B)
  no : ¬HasRainbowCopy c (2::(2*a+1)::J)
  positive : 1≤a

theorem getSingleFold (hc : HasRainbowCopy c ((2*a+2)::J))
    (hno : ¬HasRainbowCopy c (2::(2*a+1)::J)) (ha : 1≤a) :
    ∃ G W A B, SingleFold c G W A B a J := by
  obtain ⟨G,S,hr,ht⟩ := tilesByCopy hc
  obtain ⟨P,hp,hl,hj⟩ := ht.rest (by omega)
  refine ⟨G,_,verts P,_,hr,?_,hj,cutApart S (verts P),rfl,hno,ha⟩
  rw [←hl];exact Tiles.ofPath hp

namespace SingleFold
variable (h : SingleFold c G W A B a J)
include h

theorem sizes : n=2*a+2+J.sum+card W ∧ apart W A ∧ apart W B := by
  have hh := cardOutside (unionV A B)
  rw [←h.rows,sizeDisjoint h.split,←h.folded.2,←h.others.2] at hh
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hh
  rw [h.rows] at *
  exact ⟨hh.symm,fun _ h ha => h (.inl ha),fun _ h hb => h (.inr hb)⟩

theorem blockedOrdinary : ¬Packs G (unionV W B) (2::J) := by
  obtain ⟨P,hp,hl,-⟩ := h.folded.first (by omega)
  have ha : Packs G A [2*a+1] :=
    Packs.fromLong ⟨P,hp,hl⟩ (by simp) (by simp)
  intro ht
  have hv := ha.append ht (fun i hi hh => hh.elim (fun hr => h.sizes.2.1 i hr hi) (h.split i hi))
  exact h.no ((hv.perm (List.Perm.swap ..)).rainbowCopy h.full)

theorem freeRows : noCross G W W := by
  intro i j hi hj he
  have hx : Packs G W [2] := Packs.single (path2 hi hj he) rfl
  exact h.blockedOrdinary (hx.append h.others.1 h.sizes.2.2)

theorem guard (hx : W x) : card (into G A x)<a := by
  obtain ⟨P,hp,hl,he⟩ := h.folded.first (by omega)
  have hh : ¬Packs G (unionV W A) [2*a+1,2] := by
    intro hh
    have hv := hh.append h.others.1 (fun i hi hb => hi.elim
      (fun hr => h.sizes.2.2 i hr hb) (fun ha => h.split i ha hb))
    exact h.no ((hv.perm (List.Perm.swap ..)).rainbowCopy h.full)
  have hu : x∉P := fun hi => h.sizes.2.1 _ hx (he ▸ hi : A x)
  have hn := localGuard (Or.inl hx : unionV W A x)
    (pathWiden hp (fun _ hi => .inr hi)) h.positive hl hu hh
  exact Nat.lt_of_le_of_lt (hitsInto (G:=G) (x:=x) (P:=P)
    (show inside A (verts P) by rw [he];exact fun _ hi => hi)) hn

end SingleFold


theorem intoDisjoint (G : Graph n) (x : Fin n) (h : apart A B) :
    card (into G (unionV A B) x)=card (into G A x)+card (into G B x) := by
  have he : into G (unionV A B) x = unionV (into G A x) (into G B x) := by
    funext i;apply propext;unfold into unionV;grind
  rw [he,sizeDisjoint (fun i hi hj => h i hi.1 hj.1)]

theorem intoSplit (G : Graph n) (x : Fin n) (h : inside A B) :
    card (into G B x)=card (into G A x)+card (into G (diffV B A) x) := by
  have he : unionV A (diffV B A)=B := by
    funext i;apply propext;unfold unionV diffV;have := h i;grind
  have ht := intoDisjoint G x (cutApart B A)
  rwa [he] at ht

namespace SingleFold
variable (h : SingleFold c G W A B a J)
include h

theorem degree (hx : W x) : deg G x+1≤a+card (into G B x) := by
  have hd : inside (neighbors G x) (unionV A B) := by
    intro j hj
    apply Classical.byContradiction
    intro he
    exact h.freeRows x j hx (by rw [h.rows];exact he) hj
  have hh : deg G x≤card (into G (unionV A B) x) :=
    cardMono (show inside (neighbors G x) _ from fun _ hi => ⟨hd _ hi,hi⟩)
  rw [intoDisjoint G x h.split] at hh
  have := h.guard hx
  omega

theorem block (hh : J.Perm (k::F)) (ht : Tiles G T [k]) (hs : inside T B)
    (hu : Tiles G (diffV B T) F) : Stopped G W T k := by
  have ha := h.sizes.2.2
  refine ⟨fun i hi hj => ha i hi (hs _ hj),ht,?_⟩
  intro he
  have he' : apart (unionV W T) (diffV B T) :=
    fun i hi hj => hi.elim (fun hi => ha _ hi hj.1) hj.2
  have hv := ((he.append hu.1 he').perm
    ((List.Perm.swap _ _ F).trans (hh.symm.cons 2)))
  exact h.blockedOrdinary (hv.mono (fun i hi => hi.elim
    (fun hi => hi.elim Or.inl (fun h' => .inr (hs _ h'))) (fun h' => .inr h'.1)))

theorem spareTwo (hj : J=(2*t+1)::evenSpare d) :
    ∃ U, inside U B ∧ Stopped G W U (2*t+1) ∧ EvenStop G W (diffV B U) d := by
  subst J
  obtain ⟨P,hp,hl,ht⟩ := h.others.rest (by omega)
  have hi := hp.2.2.1
  have hu : Tiles G (verts P) [2*t+1] := by rw [←hl];exact Tiles.ofPath hp
  refine ⟨verts P,hi,h.block (.refl _) hu hi ht,ht,?_⟩
  intro hd
  have he : evenSpare d=[2*d] := ite_eq_right (by omega : d≠0)
  have hv : diffV B (diffV B (verts P))=verts P := by
    funext i;apply propext;unfold diffV;have := hi i;grind
  rw [he] at ht
  exact h.block (F:=[2*t+1]) (by rw [he];exact List.Perm.swap ..) ht
    (diff_in _ _) (by rw [hv];exact hu)

theorem smallPrice (hr : Reserved c R u v (allV n))
    (hj : J=(2*t+1)::evenSpare d) (ht : 1≤t)
    (hw : 2≤card W) (h₂ : card W=2 → t≤3 ∧ d≤4)
    (h₃ : card W=3 → t≤3 ∨ d≤4) :
    UsesColors c+1≤countIn R (free u v)+2*(a+t+d)+(if card W=2 then 1 else 0) ∧
      ∃ z, deg G z+1≤a+t+d := by
  obtain ⟨U,hu,hU,hB⟩ := h.spareTwo hj
  obtain ⟨x,y,hx,hy,hn,hd⟩ := hU.jointRows ht hB hw h₂ h₃
  have h₁ := h.degree hx
  have h₂ := h.degree hy
  rw [intoSplit G x hu] at h₁
  rw [intoSplit G y hu] at h₂
  have hh := reserveVs hr h.full hn
  refine ⟨by omega,?_⟩
  by_cases he : deg G x+1≤a+t+d
  · exact ⟨x,he⟩
  exact ⟨y,by split at hd <;> omega⟩

end SingleFold

end
end MixedForest
