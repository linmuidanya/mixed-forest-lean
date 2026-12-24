import MixedForest.Small34

/-! # Paths on disjoint subsets of a fixed representative -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {P Q : WalkList n}

/-- A list of vertex-disjoint paths in an uncolored graph on a
specified support. In particular this carries no coloring assumption. -/
def Packs (G : Graph n) (S : VSet n) (F : List Nat) : Prop :=
  ∃ ps, IsCopy F ps ∧ inside (verts ps.flatten) S ∧ ∀ P ∈ ps, linked G P

theorem Packs.perm (hp : Packs G S F) (he : F.Perm J) : Packs G S J := by
  obtain ⟨ps,⟨hl,hd⟩,hs,hg⟩ := hp
  obtain ⟨qs,hq,hr⟩ := permPieces he hl
  exact ⟨qs,⟨hq,hr.flatten.nodup_iff.mp hd⟩,
    fun _ h => hs _ (hr.flatten.mem_iff.mpr h),fun p h => hg p (hr.mem_iff.mpr h)⟩

theorem Packs.mono (hp : Packs G S F) (hi : inside S T) : Packs G T F := by
  obtain ⟨ps,hc,hs,hg⟩ := hp
  exact ⟨ps,hc,fun x h => hi x (hs x h),hg⟩

theorem Packs.lift (hp : Packs G S F) (hi : subgraph G R) : Packs R S F := by
  obtain ⟨ps,hc,hs,hg⟩ := hp
  exact ⟨ps,hc,hs,fun P h e he => hi e (hg P h _ he)⟩

theorem Packs.copy (hp : Packs G S F) : copyIn G F := by
  obtain ⟨ps,hc,_,hg⟩ := hp
  refine ⟨ps,hc,?_⟩
  intro e he
  obtain ⟨P,hP,he⟩ := List.mem_flatMap.mp he
  exact hg P hP _ he

theorem Packs.rainbowCopy (hp : Packs G S F) (hr : rep c G) : HasRainbowCopy c F :=
  repCopy hr hp.copy

theorem Packs.cut (hp : pathOn G S P) (hl : P.length=F.sum) :
    Packs G S F := by
  obtain ⟨ps,hP,he,hg⟩ := cutPath F P hl
  refine ⟨ps,⟨hP,by rw [he];exact hp.2.1⟩,by rw [he];exact hp.2.2.1,?_⟩
  exact fun Q hQ e h => hp.2.2.2 _ (hg e (List.mem_flatMap.mpr ⟨Q,hQ,h⟩))

theorem Packs.single (hp : pathOn G S P) (hl : P.length=k) : Packs G S [k] :=
  Packs.cut hp (by simpa)

theorem Packs.fromLong (hp : hasPath G S k) (hf : 0 < F.sum) (hl : F.sum ≤ k) :
    Packs G S F := by
  obtain ⟨P,hp,hP⟩ := hp
  obtain ⟨Q,hq,hQ⟩ := pathLengthDown hp hf (by omega)
  exact Packs.cut hq hQ

theorem Packs.append (ha : Packs G S F) (hb : Packs G T J) (hd : apart S T) :
    Packs G (unionV S T) (F++J) := by
  obtain ⟨ps,⟨hp,hp'⟩,ha,hg⟩ := ha
  obtain ⟨qs,⟨hq,hq'⟩,hb,hh⟩ := hb
  refine ⟨ps++qs,⟨by simp [hp,hq],?_⟩,?_,?_⟩
  · rw [List.flatten_append]
    exact List.nodup_append.mpr ⟨hp',hq',fun x hx y hy he =>
      hd _ (ha _ hx) (he.symm ▸ hb _ hy)⟩
  · rw [List.flatten_append]
    exact fun _ h => (List.mem_append.mp h).imp (ha _) (hb _)
  exact fun Q h => (List.mem_append.mp h).elim (hg Q) (hh Q)

theorem Packs.cons (hp : pathOn G S P) (hl : P.length=k) (hq : Packs G T F)
    (hd : apart S T) : Packs G (unionV S T) (k::F) :=
  (Packs.single hp hl).append hq hd

theorem exactSupport (hp : pathOn G S P) : pathOn G (verts P) P :=
  ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩

theorem pairPaths (hp : pathOn G S P) (hq : pathOn G T Q)
    (hd : apart (verts P) (verts Q)) (hl : P.length=k) (hm : Q.length=m) :
    Packs G (verts (P++Q)) [k,m] :=
  (Packs.cons (exactSupport hp) hl (Packs.single (exactSupport hq) hm) hd).mono
    (fun _ h => List.mem_append.mpr h)

theorem pathsFromPair (hk : 0 < k) (hm : 0 < m) (h : HasRainbowCopy c [k,m]) :
    ∃ G P Q, rep c G ∧ pathOn G (allV n) P ∧ pathOn G (allV n) Q ∧
      apart (verts P) (verts Q) ∧ P.length=k ∧ Q.length=m := by
  obtain ⟨ps,⟨he,hd⟩,hr⟩ := h
  obtain ⟨G,hG,hpaths⟩ := representativeOfLists hr
  obtain ⟨P,ts,rfl,hP,ht⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨Q,rfl,hQ⟩ := List.map_eq_singleton_iff.mp ht
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd
  obtain ⟨hp,hq,hsep⟩ := List.nodup_append.mp hd
  exact ⟨G,P,Q,hG,⟨List.ne_nil_of_length_pos (by omega),hp,fun _ _ => trivial,hpaths P (by simp)⟩,
    ⟨List.ne_nil_of_length_pos (by omega),hq,fun _ _ => trivial,hpaths Q (by simp)⟩,
    fun i hi hj => hsep i hi i hj rfl,hP,hQ⟩

end
end MixedForest
