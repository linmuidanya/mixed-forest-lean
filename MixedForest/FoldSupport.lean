import MixedForest.TwoRows

/-! # The folded path with other components left intact -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P V D : WalkList n} {s : Nat} {d : Fin n}
theorem localGap (hsx : S x)
    (hp : pathOn R S (D ++ (a::b::V)))
    (hx : x ∉ D ++ (a::b::V)) (hu : D.getLast? = some u) (hv : V.head? = some v)
    (h1 : adj R x u) (h2 : adj R x v)
    (hl : (D ++ a::b::V).length = m+1) :
    Packs R S [m,2] := by
  have hU : D ≠ [] := by intro h;rw [h] at hu;contradiction
  have hV : V ≠ [] := by intro h;rw [h] at hv;contradiction
  have hq := kpRight hp (by simp)
  have ha := indexAdj hq.2.2.2 hq.2.1 (i:=0) (x:=a) (y:=b) rfl rfl
  have hd := List.nodup_append.mp hp.2.1
  have ht : pathOn R S V := kpRight (A:=[a,b]) hq hV
  have hsep : apart (verts D) (verts (x::V)) := by
    intro z hz hm
    rcases List.mem_cons.mp hm with h|h
    · exact hx (List.mem_append_left _ (h ▸ hz))
    exact hd.2.2 z hz z (by simp [h]) rfl
  have hh := kpJoin (vinePrefix hp hU)
    (pathPrepend ht hv h2 hsx (fun h => hx (by simp [h]))) hu rfl (adjSym h1) hsep
  have hfree : inside (verts (D ++ x::V)) (free a b) := by
    intro z hz
    simp at hx
    have hD := hd.2.1
    simp at hD
    have hD' := hd.2.2
    simp only [List.mem_cons] at hD'
    unfold verts at hz
    simp at hz
    unfold free
    grind
  have hi := path2 (hq.2.2.1 a (by simp [verts])) (hq.2.2.1 b (by simp [verts])) ha
  refine packsTogether hh hi ?_ (by simp at hl ⊢;omega) rfl
  intro z hz ht
  exact (List.mem_cons.mp ht).elim (hfree _ hz).1 (fun h => (hfree _ hz).2 (List.mem_singleton.mp h))


theorem localFirst (hsx : S x) (hp : pathOn R S (a::b::d::V))
    (hx : x ∉ (a::b::d::V)) (h1 : adj R x d)
    (hl : (a::b::d::V).length = m+1) :
    Packs R S [m,2] := by
  have ha := indexAdj hp.2.2.2 hp.2.1 (i:=0) (x:=a) (y:=b) rfl rfl
  have ht := kpRight (A:=[a,b]) (B:=d::V) hp (by simp)
  have hh := pathPrepend ht rfl h1 hsx (by simp at hx; simp [hx])
  have hf : inside (verts (x::d::V)) (free a b) := by
    intro v hv
    have hnd := hp.2.1
    simp [verts] at hnd hv hx
    unfold free
    grind
  have hi := path2 (hp.2.2.1 a (by simp [verts])) (hp.2.2.1 b (by simp [verts])) ha
  refine packsTogether hh hi ?_ (by simp at hl ⊢;omega) rfl
  intro z hz ht
  exact (List.mem_cons.mp ht).elim (hf _ hz).1 (fun h => (hf _ hz).2 (List.mem_singleton.mp h))

theorem localGuard (hsx : S x) (hp : pathOn R S P)
    (hs : 1 ≤ s) (hl : P.length = 2*s+2) (hx : x ∉ P)
    (hn : ¬Packs R S [2*s+1,2]) :
    hits (neighbors R x) P < s := by
  have hpath : ¬ hasPath R S (P.length+1) := by
    intro h
    apply hn
    exact Packs.fromLong h (by simp) (by simp;omega)
  apply evenRowCount hs hl
  · intro i a b h1 h2 ha hb
    obtain ⟨D,V,rfl,hU,hV⟩ := indexSplit h1 h2
    obtain ⟨D',rfl⟩ := List.getLast?_eq_some_iff.mp hU
    obtain ⟨V',rfl⟩ := List.head?_eq_some_iff.mp hV
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hp hx hpath
    exact hpath ⟨_,adjacentInsert (P:=D') hp hsx hx ha hb,by simp;omega⟩
  · exact fun i hi ha => hpath ⟨_,pathPrepend hp hi ha hsx hx,rfl⟩
  · exact fun i hi ha => hpath ⟨_,pathSnoc hp hi (adjSym ha) hsx hx,by simp⟩
  · rintro i j k V rfl ha
    exact hn (localFirst hsx hp hx ha hl)
  · rintro D k i j rfl ha
    have ht := vineReversePath hp
    have hx' : x ∉ (D ++ [k,i,j]).reverse := by rwa [List.mem_reverse]
    have hL : (D ++ [k,i,j]).reverse.length = 2*s+1+1 := by simpa using hl
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append] at ht hx' hL
    exact hn (localFirst hsx ht hx' ha hL)
  rintro D V i j k l rfl h1 h2
  have he : D ++ i::j::k::l::V = (D ++ [i]) ++ j::k::l::V := by simp
  rw [he] at hp hl hx
  exact hn (localGap (V:=l::V) hsx hp hx (by simp) rfl h1 h2 hl)



theorem localPairGuard (hr : rep c R) (_hs : 1 ≤ s) (_hm : 1 ≤ m)
    (hp : pathOn R (allV n) P) (hq : pathOn R (allV n) V)
    (_hsep : apart (verts P) (verts V)) (hl : P.length=2*s+2) (hk : V.length=2*m)
    (hno : ¬HasRainbowCopy c [2*s+1,2*m,2]) :
    ¬Packs R (outside (verts V)) [2*s+1,2] ∧
    ¬Packs R (outside (verts P)) [2*m,2] := by
  have hA : Packs R (verts P) [2*s+1] :=
    Packs.fromLong ⟨P,exactSupport hp,hl⟩ (by simp) (by simp)
  constructor
  · intro h
    have hb := h.append (Packs.single (exactSupport hq) hk) (fun _ hu hv => hu hv)
    exact hno ((hb.perm ((List.Perm.swap _ _ []).cons _)).rainbowCopy hr)
  intro h
  exact hno ((hA.append h (fun _ hu hv => hv hu)).rainbowCopy hr)

theorem noFreeEdge (_hm : 1 ≤ m) (hq : pathOn R T V) (hk : V.length=2*m)
    (hf : ¬Packs R T [2*m,2]) (hx : T x) (hy : T y) (ho : x ∉ V) (ho' : y ∉ V) :
    ¬adj R x y := by
  intro he
  apply hf
  exact packsTogether hq (path2 hx hy he)
    (by simp [apart,verts];grind) hk rfl

theorem foldDegree (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hp : pathOn R (allV n) P) (hq : pathOn R (allV n) V)
    (hsep : apart (verts P) (verts V)) (hl : P.length=2*s+2) (hk : V.length=2*m)
    (h1 : ¬Packs R (outside (verts V)) [2*s+1,2])
    (h2 : ¬Packs R (outside (verts P)) [2*m,2]) (hx : x ∉ P++V) :
    deg R x ≤ s-1+hits (neighbors R x) V := by
  obtain ⟨ho,ho'⟩ := not_or.mp (mt List.mem_append.mpr hx)
  have ht := localGuard (S:=outside (verts V)) ho' (pathWiden (exactSupport hp) hsep) hs hl ho h1
  have hq' : pathOn R (outside (verts P)) V :=
    pathWiden (exactSupport hq) (fun z hz h => hsep z h hz)
  have hi : inside (neighbors R x) (verts (P++V)) := by
    intro y hy
    apply Classical.byContradiction
    intro h
    obtain ⟨hy1,hy2⟩ := not_or.mp (mt List.mem_append.mpr h)
    exact noFreeEdge hm hq' hk h2 ho hy1 ho' hy2 hy
  have hh := countNeighbors hi
  rw [hitsAppend] at hh
  omega

theorem twoBlockPrice (hr : Reserved c R u v (allV n))
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hn : 2*(s+m)+4 ≤ n)
    (hsmall : n=2*(s+m)+4 → m ≤ 4)
    (hfold : HasRainbowCopy c [2*s+2,2*m])
    (hno : ¬HasRainbowCopy c [2*s+1,2*m,2]) :
    UsesColors c ≤ countIn R (free u v) + (2*(s+m)-1) := by
  obtain ⟨G,P,Q,hG,hp,hq,hsep,hl,hk⟩ := pathsFromPair (by omega) (by omega) hfold
  obtain ⟨h1,h2⟩ := localPairGuard hG hs hm hp hq hsep hl hk hno
  have hq' : pathOn G (outside (verts P)) Q :=
    pathWiden (exactSupport hq) (fun z hz h => hsep z h hz)
  let W := outside (verts (P++Q))
  have hn' : (P++Q).Nodup :=
    List.nodup_append.mpr ⟨hp.2.1,hq.2.1,by rintro a ha b hb rfl;exact hsep _ ha hb⟩
  have hw : (P++Q).length + card W = n := by rw [←cardList hn'];exact cardOutside _
  rw [List.length_append,hl,hk] at hw
  obtain ⟨x,y,hx,hy,he,ht⟩ := ordinaryPairLow (W:=W) hm hq' hk h2
    (fun _ h he => h (List.mem_append_left _ he))
    (fun _ h he => h (List.mem_append_right _ he)) (by omega) (fun h => hsmall (by omega))
  have hf := foldDegree hs hm hp hq hsep hl hk h1 h2 hx
  have hg := foldDegree hs hm hp hq hsep hl hk h1 h2 hy
  have := reserveVs hr hG he
  omega

end
end MixedForest
