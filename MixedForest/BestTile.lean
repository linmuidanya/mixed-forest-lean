import MixedForest.BlockControl

/-! # Choosing a folded packing with maximum unused degree sum -/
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


def weight (G : Graph n) (S : VSet n) := ((vertices S).map (deg G)).sum

theorem weightPath (G : Graph n) (h : P.Nodup) :
    weight G (verts P)=(P.map (deg G)).sum := by
  have hπ : (vertices (verts P)).Perm P :=
    (List.perm_ext_iff_of_nodup (distinctVertices _) h).mpr (fun _ => vertexMem)
  exact perm_total (hπ.map (deg G))

theorem weightUnion (G : Graph n) (h : apart A B) :
    weight G (unionV A B)=weight G A+weight G B := by
  have hd : (vertices A++vertices B).Nodup := List.nodup_append.mpr
    ⟨distinctVertices _,distinctVertices _,fun i hi j hj he =>
      h i (vertexMem.mp hi) (he.symm ▸ vertexMem.mp hj)⟩
  have hπ : (vertices (unionV A B)).Perm (vertices A++vertices B) :=
    (List.perm_ext_iff_of_nodup (distinctVertices _) hd).mpr (by
      intro i;simp only [List.mem_append,vertexMem,unionV])
  unfold weight
  rw [perm_total (hπ.map (deg G)),List.map_append,List.sum_append]

structure BestTile (G : Graph n) (W T : VSet n) (F : List Nat) : Prop where
  tile : Tiles G T F
  free : apart W T
  best : ∀ U, inside U (unionV T W) → Tiles G U F → weight G T ≤ weight G U

theorem bestTile (ht : Tiles G S F) :
    ∃ T, BestTile G (outside T) T F := by
  obtain ⟨_,⟨T,hT,rfl⟩,hh⟩ := natMinimum (fun k => ∃ T, Tiles G T F ∧ weight G T=k)
    ⟨_,_,ht,rfl⟩
  exact ⟨T,hT,fun _ h hh => h hh,fun _ _ hu => hh _ ⟨_,hu,rfl⟩⟩

theorem BestTile.split (h : BestTile G W (unionV A B) (F++J))
    (ha : Tiles G A F) (hb : Tiles G B J) (hs : apart A B) :
    BestTile G W A F ∧ BestTile G W B J := by
  have hl : apart W A := fun i hi hj => h.free i hi (.inl hj)
  have hr : apart W B := fun i hi hj => h.free i hi (.inr hj)
  refine ⟨⟨ha,hl,?_⟩,hb,hr,?_⟩
  · intro U hi hu
    have ht : apart U B := fun i hh => (hi i hh).elim (hs _) (hr _)
    have := h.best _ (by
      intro i hh;rcases hh with hh|hh
      · exact (hi _ hh).elim (fun h => .inl (.inl h)) Or.inr
      exact .inl (.inr hh)) (hu.plus hb ht)
    rw [weightUnion G hs,weightUnion G ht] at this;omega
  intro U hi hu
  have ht : apart A U := fun i hh hj =>
    (hi i hj).elim (hs _ hh) (fun h => hl _ h hh)
  have := h.best _ (by
    intro i hh;rcases hh with hh|hh
    · exact .inl (.inl hh)
    exact (hi _ hh).elim (fun h => .inl (.inr h)) Or.inr) (ha.plus hu ht)
  rw [weightUnion G hs,weightUnion G ht] at this;omega

theorem supportDiff (h : inside A B) : unionV A (diffV B A) = B := by
  funext i;apply propext;have := h i;unfold unionV diffV;grind

theorem BestTile.first (h : BestTile G W B (k::F))
    (hp : pathOn G B P) (hl : P.length=k) (ht : Tiles G (diffV B (verts P)) F) :
    BestTile G W (verts P) [k] ∧ BestTile G W (diffV B (verts P)) F := by
  have ha : Tiles G (verts P) [k] := hl ▸ Tiles.ofPath hp
  exact BestTile.split (by rw [supportDiff hp.2.2.1];exact h) ha ht (cutApart _ _)

theorem BestTile.sites (h : BestTile G W (verts P) [k]) (hp : pathOn G S P)
    (hl : P.length=k) (b : Nat) : paysSites G b W P := by
  intro y hy hd L i Z he hb hn
  subst P
  have ho : y∉L++i::Z := fun h' => h.free _ hy h'
  have hu := bracketMove (V:=[i]) (pathWiden hp (T:=allV n) (by simp [inside,allV]))
    (x:=y) (by trivial) ho hb
  have ht : Tiles G (verts (L++y::Z)) [k] := by
    rw [←show (L++y::Z).length=k by simpa using hl]
    exact Tiles.ofPath hu
  have hh := h.best _ (by
    intro j hj;rcases List.mem_append.mp hj with h'|h'
    · exact .inl (List.mem_append_left _ h')
    rcases List.mem_cons.mp h' with rfl|h'
    · exact .inr hy
    exact .inl (by simp [verts,h'])) ht
  rw [weightPath G hp.2.1,weightPath G hu.2.1] at hh
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hh
  exact hn ⟨by simp [verts],by omega⟩


theorem FoldIncident.optimized (h : FoldIncident c F G W A B a J) :
    ∃ W A B, FoldIncident c F G W A B a J ∧
       BestTile G W A [2*a+2] ∧ BestTile G W B J := by
  have ht : Tiles G (unionV A B) ((2*a+2)::J) := h.folded.plus h.others h.split
  obtain ⟨S,hS⟩ := bestTile ht
  obtain ⟨P,hp,hl,hj⟩ := hS.tile.rest (by omega)
  obtain ⟨hl',hr'⟩ := hS.first hp hl hj
  exact ⟨_,_,_,⟨⟨h.full,hl'.tile,hj,cutApart _ _,by rw [supportDiff hp.2.2.1],
    h.no,h.positive⟩,h.least,h.order,h.large,h.lengths,h.price⟩,hl',hr'⟩

theorem FoldIncident.twoExceptions (h : FoldIncident c F G W A B a J)
    (hb : matchingBudget F=b+2) : card W ≤ card (lowIn G b W)+2 := by
  let U := diffV W (lowIn G b W)
  have hi : inside U W := fun _ h => h.1
  have hU : card U≤2 := by
    apply Nat.le_of_not_gt;intro hw
    have hf := h.toSingleFold.exposed.shrink hi
    have ha := h.parameters.2.1
    have he := hf.price h.lengths hw
    have hs := contactsMin (G:=G) (k:=b+1) hf.off (by
      intro x hx
      have hl : b<deg G x :=
        Nat.lt_of_not_ge (fun he => hx.2 ⟨hx.1,he⟩)
      have he : neighbors G x=into G (unionV A B) x := by
        funext y;apply propext
        refine ⟨fun ha => ⟨?_,ha⟩,And.right⟩
        apply Classical.byContradiction;intro hn
        exact h.freeRows x y hx.1 (by rw [h.rows];exact hn) ha
      unfold deg at hl
      rw [he] at hl
      exact hl)
    rw [show a-1+matchingBudget J=b by have := h.positive;omega] at he
    rw [Nat.add_mul,Nat.one_mul] at hs
    omega
  have := cardSubtract (show inside (lowIn G b W) W from fun _ h => h.1)
  unfold U at hU
  omega

end
end MixedForest
