import MixedForest.ShortOne

/-! # A color absent after deleting a single vertex -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem ambientDegree (G : Graph n) (x : Fin n) :
    degreeIn G (allV n) x = deg G x := by
  have h : induced G (allV n)=G := by funext e;apply propext;simp [induced,endsIn,allV]
  unfold degreeIn;rw [h]

theorem lessOrder (G : Graph n) (x : Fin n) : deg G x < n := by
  have h := degree_lt_card G (S:=allV n) (x:=x) trivial
  rwa [ambientDegree,cardAll] at h

theorem privateSpoke (hr : rep c G) (hn : ¬HasRainbowCopy c F)
    (hk : antiRamsey (n-1) F < UsesColors c) (x : Fin n) :
    ∃ y, adj G x y ∧ col c x y ∉ survivors c x := by
  apply Classical.byContradiction
  intro he
  have h : UsesColors c ≤ (survivors c x).length := by
    apply lenSubset (distinctErase _)
    intro i hi
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    obtain ⟨f,hf,hc⟩ := hr.2 e
    by_cases hfx : incident f x
    · have ha : f ∈ edgeBetween x (other x f) := by simp [recover hfx]
      rw [←hc,eqCol c ha]
      exact Classical.byContradiction fun h' => he ⟨_,⟨f,ha,hf⟩,h'⟩
    exact memSurvivors.mpr ⟨f,hfx,hc⟩
  have h1 := removeOneCard (X:=allV n) (x:=x) trivial
  rw [cardAll] at h1
  apply hn
  apply InCopy.forget (S:=without (allV n) x)
  apply paletteCopy
  rw [show card (without (allV n) x)=n-1 by omega]
  have hh : induced (complete n) (without (allV n) x)=endsIn (without (allV n) x) := by
    funext e;apply propext;simp [induced,complete]
  unfold survivors at h
  rw [hh] at h
  exact Nat.lt_of_lt_of_le hk h

theorem privateJoin (hr : rainbow c G) (ha : adj G x y)
    (he : col c x y ∉ survivors c x) (hf : InCopy c (free x y) F) :
    HasRainbowCopy c (2::F) := by
  obtain ⟨ps,hp,hc,hs⟩ := hf
  have hx : outside (verts ps.flatten) x := fun h => (hs _ h).1 rfl
  have hy : outside (verts ps.flatten) y := fun h => (hs _ h).2 rfl
  obtain ⟨e,he',hg⟩ := ha
  apply joinCopy hp hc hr (P:=[x,y]) _ rfl
  apply path2 hx hy
  refine ⟨e,he',hg,?_⟩
  intro h
  obtain ⟨f,hf,h⟩ := List.mem_map.mp h
  obtain ⟨P,hP,hf⟩ := List.mem_flatMap.mp hf
  apply he;apply memSurvivors.mpr
  exact ⟨f,fun hv => hx (List.mem_flatten.mpr ⟨P,hP,pathEnds hf x hv⟩),h.trans (eqCol c he')⟩

theorem privateCost (hr : rep c G) (hn : ¬HasRainbowCopy c (2::F))
    (h1 : antiRamsey (n-1) (2::F) < UsesColors c) (x : Fin n) :
    ∃ y, adj G x y ∧ UsesColors c + 1 ≤ antiRamsey (n-2) F + deg G x + deg G y := by
  obtain ⟨y,ha,hc⟩ := privateSpoke hr hn h1 x
  have he := eraseCount G (allV n) y
  have he' := eraseCount G (without (allV n) y) x
  have hd := eraseDegree G (S:=allV n) (x:=y) (y:=x) trivial trivial (adjNe ha)
  rw [ite_eq_left (adjSym ha),ambientDegree] at hd
  rw [countAllEdges,repSize hr,ambientDegree] at he
  rw [free_eq] at he'
  have ht : countIn G (free x y) ≤ antiRamsey (n-2) F := by
    apply Nat.le_of_not_gt;intro h
    apply hn
    apply privateJoin hr.1 ha hc
    have := free_card (adjNe ha)
    apply countCopy hr.1
    rwa [show card (free x y)=n-2 by omega]
  exact ⟨y,ha,by omega⟩

theorem forcedDegree (hr : rep c G) (hn : ¬HasRainbowCopy c (2::F))
    (h1 : antiRamsey (n-1) (2::F) < UsesColors c)
    (h2 : antiRamsey (n-2) F+n+k ≤ UsesColors c+2) (x : Fin n) :
    k ≤ deg G x ∧ (deg G x=k → ∃ y, n ≤ deg G y+1) := by
  obtain ⟨y,_,h⟩ := privateCost hr hn h1 x
  have := lessOrder G y
  exact ⟨by omega,fun he => ⟨y,by omega⟩⟩

end
end MixedForest
