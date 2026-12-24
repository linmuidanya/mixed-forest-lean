import MixedForest.Pack

/-! # Insertion of exterior rows into an ordinary path -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q V D : WalkList n}

theorem packsTogether (hp : pathOn G S P) (hq : pathOn G S Q)
    (hd : apart (verts P) (verts Q)) (hl : P.length=k) (hm : Q.length=m) :
    Packs G S [k,m] :=
  (pairPaths hp hq hd hl hm).mono fun _ h =>
    (List.mem_append.mp h).elim (hp.2.2.1 _) (hq.2.2.1 _)

/-- A row meeting at least half of a path can be inserted.
The permutation records exactly the vertices still available. -/
theorem insertRow (hp : pathOn G S P) (hx : S x) (ho : x ∉ P)
    (hh : P.length ≤ 2*hits (neighbors G x) P) :
    ∃ Q, pathOn G S Q ∧ Q.Perm (x::P) := by
  apply Classical.byContradiction
  intro h
  have he : ∀ v, P.getLast? = some v → ¬neighbors G x v := fun v hv ha =>
    h ⟨_,pathSnoc hp hv (adjSym ha) hx ho,List.perm_append_comm (l₂:=[x])⟩
  have hs : spaced (neighbors G x) P := by
    intro i a b h1 h2 ha hb
    obtain ⟨U,V,rfl,hu,hv⟩ := indexSplit h1 h2
    have hn : x ∉ V := fun h => ho (List.mem_append.mpr (Or.inr h))
    have hU : U ≠ [] := by intro e;rw [e] at hu;contradiction
    have hV : V ≠ [] := by intro e;rw [e] at hv;contradiction
    have hv' := pathPrepend (kpRight hp hV) hv hb hx hn
    have hd : apart (verts U) (verts (x::V)) := by
      intro t ht h'
      rcases List.mem_cons.mp h' with e|e
      · exact ho (List.mem_append_left _ (e ▸ ht))
      exact (List.nodup_append.mp hp.2.1).2.2 t ht t e rfl
    have hq := kpJoin (vinePrefix hp hU) hv' hu rfl (adjSym ha) hd
    exact h ⟨_,hq,List.perm_middle⟩
  have hh' := spacedBound hs he
  have ha := (hh'.2 (by omega) 0 (P.head hp.1) (by rw [← List.head?_eq_getElem?];exact List.head?_eq_some_head hp.1)).mpr rfl
  exact h ⟨_,pathPrepend hp (List.head?_eq_some_head hp.1) ha hx ho,List.Perm.refl _⟩

theorem doubleInsert (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P)
    (ho' : y ∉ P) (hn : x ≠ y)
    (h1 : P.length ≤ 2*hits (neighbors G x) P)
    (h2 : P.length+1 ≤ 2*hits (neighbors G y) P) :
    hasPath G S (P.length+2) := by
  obtain ⟨Q,hq,hQ⟩ := insertRow hp hx ho h1
  have hlen := hQ.length_eq
  rw [List.length_cons] at hlen
  have hY : y ∉ Q := fun h => ho' ((List.mem_cons.mp (hQ.mem_iff.mp h)).resolve_left hn.symm)
  have hh : hits (neighbors G y) Q = hits (neighbors G y) (x::P) :=
    (hQ.filter _).length_eq
  rw [hitCons] at hh
  obtain ⟨L,hl,hL⟩ := insertRow hq hy hY (by omega)
  exact ⟨_,hl,by rw [hL.length_eq,List.length_cons,hlen]⟩

theorem boundedSecond (hp : pathOn G S P) (hl : P.length=2*m)
    (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y ∉ P) (hn : x ≠ y)
    (hh : m < hits (neighbors G x) P) (hf : ¬Packs G S [2*m,2]) :
    hits (neighbors G y) P < m := by
  apply Nat.lt_of_not_ge
  intro h
  exact hf (Packs.fromLong (doubleInsert hp hy hx ho' ho hn.symm (by omega) (by omega))
    (by simp) (by simp [hl]))


theorem hitsRev (A : VSet n) (P : WalkList n) :
    hits A P.reverse = hits A P := by simp [hits,List.filter_reverse]

/-- When one exterior row meets the last vertex, an excess over the
joint contact bound supplies two consecutive contacts in the required
order. Reverse the suffix through that row. -/
theorem lastJoint (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P)
    (ho' : y ∉ P) (hn : x ≠ y)
    (hz : P.getLast? = some z) (ha : adj G x z)
    (hh : P.length < hits (neighbors G x) P + hits (neighbors G y) P) :
    hasPath G S (P.length+2) := by
  by_cases hy' : adj G y (P.head hp.1)
  · have hq := pathSnoc hp hz (adjSym ha) hx ho
    have he : (P++[x]).head? = some (P.head hp.1) := by
      rw [List.head?_append,List.head?_eq_some_head hp.1];rfl
    exact ⟨_,pathPrepend hq he hy' hy (by simp [ho',hn.symm]),by simp⟩
  have h1 : hits (neighbors G y) P.tail = hits (neighbors G y) P := by
    cases P with
    | nil => rfl
    | cons a Q =>
      change ¬neighbors G y a at hy'
      rw [List.tail_cons,hitCons,ite_eq_right hy']
      omega
  have h2 : hits (neighbors G x) P = hits (neighbors G x) P.dropLast+1 := by
    obtain ⟨U,hU⟩ := List.getLast?_eq_some_iff.mp hz
    rw [hU,List.dropLast_concat,hitSnoc,ite_eq_left (show neighbors G x z from ha)]
  obtain ⟨U,V,i,j,hUV,hu,hv,hi,hj⟩ :=
    jointIndex (neighbors G y) (neighbors G x) P (by omega) hp.1
  rw [hUV] at hp hz ho ho' ⊢
  have hU : U ≠ [] := by intro e;rw [e] at hu;contradiction
  have hV : V ≠ [] := by intro e;rw [e] at hv;contradiction
  have hvz : V.getLast? = some z := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hV] at hz
    rw [List.getLast?_eq_some_getLast hV]
    exact hz
  have hu' := pathSnoc (vinePrefix hp hU) hu (adjSym hi) hx
    (fun h => ho (List.mem_append_left _ h))
  have hv' := pathSnoc (pathReverse (kpRight hp hV))
    (show V.reverse.getLast?=some j by rw [List.getLast?_reverse,hv]) (adjSym hj) hy
    (fun h => ho' (List.mem_append_right _ (List.mem_reverse.mp h)))
  have hd : apart (verts (U++[x])) (verts (V.reverse++[y])) := by
    have ht := (List.nodup_append.mp hp.2.1).2.2
    simp [apart,verts] at ho ho' ⊢
    grind
  have he : (V.reverse++[y]).head?=some z := by
    rw [List.head?_append,List.head?_reverse,hvz];rfl
  exact ⟨_,kpJoin hu' hv' (by simp) he ha hd,by simp;omega⟩

theorem jointNoEnd (hp : pathOn G S P) (hx : S x) (hy : S y) (ho : x ∉ P)
    (ho' : y ∉ P) (hn : x ≠ y) (hl : P.length=k)
    (hh : k < hits (neighbors G x) P + hits (neighbors G y) P)
    (hf : ¬Packs G S [k,2]) :
    (∀ z, P.getLast?=some z → ¬adj G x z) ∧
    (∀ z, P.head?=some z → ¬adj G x z) := by
  constructor
  · intro z hz ha
    have h := lastJoint hp hx hy ho ho' hn hz ha (by omega)
    exact hf (Packs.fromLong h (by simp) (by simp [hl]))
  intro z hz ha
  have h := lastJoint (pathReverse hp) hx hy (by simpa) (by simpa) hn
    (by rw [List.getLast?_reverse,hz]) ha (by rw [List.length_reverse,hitsRev,hitsRev];omega)
  exact hf (Packs.fromLong h (by simp) (by simp [hl]))


theorem adjacentInsert (hp : pathOn G S (P++a::b::Q))
    (hy : S y) (ho : y ∉ P++a::b::Q)
    (ha : adj G y a) (hb : adj G y b) :
    pathOn G S (P++a::y::b::Q) := by
  have ht := kpRight hp (by simp)
  have hu : pathOn G S (b::Q) := kpRight (A:=[a]) ht (by simp)
  have hv := pathPrepend hu rfl hb hy (fun h => ho (by simp [h]))
  have hw : pathOn G S (P++[a]) := vinePrefix (Q:=b::Q) (by simpa using hp) (by simp)
  have hd : apart (verts (P++[a])) (verts (y::b::Q)) := by
    have hh := (List.nodup_append.mp hp.2.1).2.2
    have hh' := ht.2.1
    simp [apart,verts] at hh' hh ho ⊢
    grind
  simpa using kpJoin hw hv (by simp) rfl (adjSym ha) hd

theorem twoGapReplace (hp : pathOn G S (P++a::u::b::Q))
    (hy : S y) (ho : y ∉ P++a::u::b::Q) (ha : adj G y a) (hb : adj G y b) :
    pathOn G S (P++a::y::b::Q) := by
  have ht := kpRight hp (by simp)
  have hu : pathOn G S (b::Q) := kpRight (A:=[a,u]) ht (by simp)
  have hv := pathPrepend hu rfl hb hy (fun h => ho (by simp [h]))
  have hw : pathOn G S (P++[a]) := vinePrefix (Q:=u::b::Q) (by simpa using hp) (by simp)
  have hd : apart (verts (P++[a])) (verts (y::b::Q)) := by
    have hh := (List.nodup_append.mp hp.2.1).2.2
    have hh' := ht.2.1
    simp [apart,verts] at hh' hh ho ⊢
    grind
  simpa using kpJoin hw hv (by simp) rfl (adjSym ha) hd

theorem heavyNoAdjacent (hp : pathOn G S (P++a::b::Q))
    (hx : S x) (hy : S y) (ho : x ∉ P++a::b::Q) (ho' : y ∉ P++a::b::Q) (hn : x ≠ y)
    (hl : (P++a::b::Q).length=k) (hh : k < 2*hits (neighbors G x) (P++a::b::Q))
    (hf : ¬Packs G S [k,2]) (ha : adj G y a) (hb : adj G y b) : False := by
  have hu := adjacentInsert hp hy ho' ha hb
  have hn' : x ∉ P++a::y::b::Q := by simp at ho ⊢;grind
  have hd : (P++a::y::b::Q).length ≤ 2*hits (neighbors G x) (P++a::y::b::Q) := by
    rw [hitsAppend,hitCons,hitCons _ y]
    rw [hitsAppend,hitCons] at hh
    simp only [List.length_append,List.length_cons] at hl ⊢
    omega
  obtain ⟨B,hB,hL⟩ := insertRow hu hx hn' hd
  apply hf
  apply Packs.cut hB
  rw [hL.length_eq]
  simp at hl ⊢
  omega

theorem blockedTwoGap (hp : pathOn G S (P++a::u::b::Q))
    (hx : S x) (hy : S y) (ho : x ∉ P++a::u::b::Q) (ho' : y ∉ P++a::u::b::Q)
    (hn : x ≠ y) (hl : (P++a::u::b::Q).length=k) (hf : ¬Packs G S [k,2])
    (ha : adj G y a) (hb : adj G y b) : ¬adj G x u := by
  intro h
  have hu := twoGapReplace hp hy ho' ha hb
  have hv := path2 hx (hp.2.2.1 u (by simp [verts])) h
  apply hf
  refine packsTogether hu hv ?_ (by simpa using hl) rfl
  have hd := hp.2.1
  simp [apart,verts,List.nodup_append] at hd ho ho' ⊢
  grind

end
end MixedForest
