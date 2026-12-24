import MixedForest.Tail

/-!
# One folded path and a literal edge
In a rainbow path on 2s+2 vertices any exterior contact at position
three releases its first two vertices. A chord through an outsider across
an interval of length three releases the middle edge of that interval.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {P U V : WalkList n} {s : Nat} {a b d z : Fin n}

theorem evenRowCount (hs : 1 ≤ s) (hl : P.length = 2*s+2)
    (ht : spaced S P) (hfirst : ∀ x, P.head? = some x → ¬S x)
    (hlast : ∀ x, P.getLast? = some x → ¬S x)
    (h3 : ∀ a b d V, P = a::b::d::V → ¬ S d)
    (h3' : ∀ U d a b, P = U ++ [d,a,b] → ¬ S d)
    (hgap : ∀ U V a b d z, P = U ++ a::b::d::z::V → S a → ¬ S z) :
    hits S P < s := by
  induction s generalizing P with
  | zero => omega
  | succ s ih =>
    obtain ⟨a,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro h;rw [h] at hl;simp at hl)
    obtain ⟨b,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro h;rw [h] at hl;simp at hl)
    obtain ⟨d,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro h;rw [h] at hl;simp at hl)
    have ha := hfirst a rfl
    have hd := h3 a b d _ rfl
    have hlen : (d::P).length = 2*s+2 := by simp only [List.length_cons] at hl ⊢;omega
    have hsp := spacedTail (spacedTail ht)
    have hlast' : ∀ x, (d::P).getLast? = some x → ¬S x := hlast
    have hcap : hits S (d::P) ≤ s := by
      obtain ⟨h1,h2⟩ := spacedBound hsp hlast'
      by_cases he : 2*hits S (d::P) = (d::P).length
      · exact (hd ((h2 he 0 d rfl).mpr rfl)).elim
      omega
    rw [hitCons,hitCons S b,ite_eq_right ha]
    by_cases hb : S b
    · rw [ite_eq_left hb]
      by_cases h0 : s = 0
      · subst s
        obtain ⟨v,Q,rfl⟩ := List.exists_cons_of_ne_nil
          (show P ≠ [] by intro h;rw [h] at hlen;simp at hlen)
        have he : Q = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hlen;omega)
        subst Q
        exact (h3' [a] b d v rfl hb).elim
      have ih' := ih (by omega) hlen hsp (by simpa using hd) hlast'
        (by
          intro i j k Q he
          exact hgap [a] Q b i j k (by simp [he]) hb)
        (fun U i j k he => h3' (a::b::U) i j k (by rw [he];rfl))
        (fun U V i j k l he => hgap (a::b::U) V i j k l (by rw [he];rfl))
      omega
    rw [ite_eq_right hb]
    omega

theorem pathForce (hr : rep c R) (hp : hasPath R S F.sum) :
    HasRainbowCopy c F :=
  rainbowContain (cut_one F) (repCopy hr (copyPath hp))

theorem singleToRep (h : HasRainbowCopy c [m]) (hm : 0 < m) :
    ∃ R, rep c R ∧ hasPath R (allV n) m := by
  obtain ⟨ps,⟨hl,hd⟩,hc⟩ := h
  obtain ⟨P,rfl,hp⟩ := List.map_eq_singleton_iff.mp hl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hc
  have hR : rainbow c (pathGraph P) := rainbowOf
    (fun e f he hf => injectList hc he hf)
  obtain ⟨R,hr,hsub⟩ := extendRainbow hR
  exact ⟨R,hr,P,⟨by intro ht;rw [ht] at hp;simp at hp;omega,
    by simpa using hd,fun _ _ => trivial,hsub⟩,hp⟩

/-- Keep the actual middle edge. The path through x skips both of
its endpoints, so the reserve really is disjoint. -/
theorem gapRelease (hr : rep c R)
    (hp : pathOn R (allV n) (U ++ (a::b::V)))
    (hx : x ∉ U ++ (a::b::V)) (hu : U.getLast? = some u) (hv : V.head? = some v)
    (h1 : adj R x u) (h2 : adj R x v)
    (hl : (U ++ a::b::V).length = m+1) :
    HasRainbowCopy c [m,2] := by
  have hU : U ≠ [] := by intro h;rw [h] at hu;contradiction
  have hV : V ≠ [] := by intro h;rw [h] at hv;contradiction
  have hq := kpRight hp (by simp)
  have ha := indexAdj hq.2.2.2 hq.2.1 (i:=0) (x:=a) (y:=b) rfl rfl
  have hd := List.nodup_append.mp hp.2.1
  have ht : pathOn R (allV n) V := kpRight (A:=[a,b]) hq hV
  have hsep : apart (verts U) (verts (x::V)) := by
    intro z hz hm
    rcases List.mem_cons.mp hm with h|h
    · exact hx (List.mem_append_left _ (h ▸ hz))
    exact hd.2.2 z hz z (by simp [h]) rfl
  have hh := kpJoin (vinePrefix hp hU)
    (pathPrepend ht hv h2 trivial (fun h => hx (by simp [h]))) hu rfl (adjSym h1) hsep
  have hfree : inside (verts (U ++ x::V)) (free a b) := by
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
  exact pathAndPair hr ha (F:=[m,2]) (by simp)
    ⟨_,⟨hh.1,hh.2.1,hfree,hh.2.2.2⟩,rfl⟩ (by simp at hl ⊢;omega)


theorem firstRelease (hr : rep c R) (hp : pathOn R (allV n) (a::b::d::V))
    (hx : x ∉ (a::b::d::V)) (h1 : adj R x d)
    (hl : (a::b::d::V).length = m+1) :
    HasRainbowCopy c [m,2] := by
  have ha := indexAdj hp.2.2.2 hp.2.1 (i:=0) (x:=a) (y:=b) rfl rfl
  have ht := kpRight (A:=[a,b]) (B:=d::V) hp (by simp)
  have hh := pathPrepend ht rfl h1 trivial (by simp at hx; simp [hx])
  have hf : inside (verts (x::d::V)) (free a b) := by
    intro v hv
    have hnd := hp.2.1
    simp [verts] at hnd hv hx
    unfold free
    grind
  exact pathAndPair hr ha (F:=[m,2]) (by simp)
    ⟨_,⟨hh.1,hh.2.1,hf,hh.2.2.2⟩,rfl⟩ (by simp at hl ⊢;omega)

theorem foldGuard (hr : rep c R) (hp : pathOn R (allV n) P)
    (hs : 1 ≤ s) (hl : P.length = 2*s+2) (hx : x ∉ P)
    (hn : ¬HasRainbowCopy c [2*s+1,2]) :
    hits (neighbors R x) P < s := by
  have hpath : ¬ hasPath R (allV n) (P.length+1) := by
    intro h
    apply hn
    apply pathForce hr (S:=allV n)
    rwa [show [2*s+1,2].sum = P.length+1 by simp;omega]
  apply evenRowCount hs hl (noInsertion hp hx hpath)
  · exact fun i hi ha => hpath ⟨_,pathPrepend hp hi ha trivial hx,rfl⟩
  · intro i hi ha
    exact hpath ⟨_,pathSnoc hp hi (adjSym ha) trivial hx,by simp⟩
  · rintro i j k V rfl ha
    exact hn (firstRelease hr hp hx ha hl)
  · rintro U k i j rfl ha
    have ht := vineReversePath hp
    have hx' : x ∉ (U ++ [k,i,j]).reverse := by rwa [List.mem_reverse]
    have hL : (U ++ [k,i,j]).reverse.length = 2*s+1+1 := by simpa using hl
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append] at ht hx' hL
    exact hn (firstRelease hr ht hx' ha hL)
  rintro U V i j k l rfl h1 h2
  have he : U ++ i::j::k::l::V = (U ++ [i]) ++ j::k::l::V := by simp
  rw [he] at hp hl hx
  exact hn (gapRelease (V:=l::V) hr hp hx (by simp) rfl h1 h2 hl)

theorem foldIndependent (hr : rep c R) (hp : pathOn R (allV n) P)
    (hl : P.length = m+1) (hm : 1 ≤ m)
    (hn : ¬HasRainbowCopy c [m,2]) (hx : x ∉ P) :
    inside (neighbors R x) (verts P) := by
  intro y hy
  apply Classical.byContradiction
  intro h
  have hfree : inside (verts P) (free x y) := by
    intro z hz
    exact ⟨fun he => hx (he ▸ hz),fun he => h (he ▸ hz)⟩
  have hq : pathOn R (free x y) P := ⟨hp.1,hp.2.1,hfree,hp.2.2.2⟩
  exact hn (pathAndPair hr hy (by simp) (pathLengthDown hq hm (by omega)) (by simp))

theorem foldRow (hr : rep c R) (hp : pathOn R (allV n) P)
    (hs : 1 ≤ s) (hl : P.length = 2*s+2) (hx : x ∉ P)
    (hn : ¬HasRainbowCopy c [2*s+1,2]) :
    deg R x ≤ s-1 := by
  have ht := countNeighbors (foldIndependent hr hp hl (by omega) hn hx)
  have hu := foldGuard hr hp hs hl hx hn
  omega


/-- Comparing the optimal reserved edge to a pair of cheap rows in
any representative costs at most their two degrees and one color. -/
theorem reserveVs (hr : Reserved c R u v (allV n))
    (hG : rep c G) (hne : x ≠ y) :
    UsesColors c ≤ countIn R (free u v) + deg G x + deg G y + 1 := by
  obtain ⟨e,he⟩ := getEdge hne
  have hh := hr.best _ x y (exchange hG e) ⟨e,he,.inl rfl⟩ trivial trivial
  have hm : countIn G (free x y) ≤ countIn (swapIn c G e) (free x y) + 1 :=
    swapSize hG.1 (endsIn (free x y)) e
  have h1 := eraseCount G (allV n) y
  rw [countAllEdges,repSize hG,degreeIn,inducedUniverse] at h1
  have h2 := eraseCount G (without (allV n) y) x
  rw [free_eq] at h2
  have h3 : degreeIn G (without (allV n) y) x ≤ deg G x :=
    cardMono (S:=neighbors (induced G (without (allV n) y)) x)
      (fun _ h => (indAdj.mp h).1)
  omega

def pairTarget (s n : Nat) :=
  max (chooseTwo (2*s) + 2) (splitValue n (s-1) + 3)

theorem foldedEven (hs : 2 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c) :
    ∃ G, rep c G ∧ hasPath G (allV n) (2*s+2) := by
  apply singleToRep (m:=2*s+2) _ (by omega)
  apply Classical.byContradiction
  intro hno
  have hu := arWitness hno
  have hp := yuanEvenPath (m:=s+1) (n:=n) (by omega) (by omega)
  rw [evenLinear (by omega) (by omega),C,show 2*(s+1)=2*s+2 by omega,
    show 2*s+2-2=2*s by omega,show s+1-2=s-1 by omega] at hp
  unfold pairTarget at hk
  omega

theorem pairPrice (hs : 2 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c)
    (hno : ¬HasRainbowCopy c [2*s+1,2])
    (hr : Reserved c R u v (allV n)) :
    UsesColors c ≤ countIn R (free u v) + (2*s-1) := by
  obtain ⟨G,hG,P,hp,hl⟩ := foldedEven hs hn hk
  obtain ⟨x,hx⟩ := freshVertex hp.2.1 (by omega)
  obtain ⟨y,hy⟩ := freshVertex (List.nodup_cons.mpr ⟨hx,hp.2.1⟩)
    (by rw [List.length_cons];omega)
  have hd := foldRow hG hp (by omega) hl hx hno
  have he := foldRow hG hp (by omega) hl (show y ∉ P from fun h => hy (by simp [h])) hno
  have := reserveVs hr hG (x:=y) (y:=x) (fun h => hy (by simp [h]))
  omega

theorem residualLower (hs : 2 ≤ s) (hn : 2*s+4 ≤ n)
    (hk : pairTarget s n ≤ UsesColors c)
    (hno : ¬HasRainbowCopy c [2*s+1,2])
    (hr : Reserved c R u v (allV n)) :
    splitValue (card (free u v)) (s-1) + 2 ≤ countIn R (free u v) ∧
    chooseTwo (2*s-1) + 2 ≤ countIn R (free u v) ∧
    ¬hasPath R (free u v) (2*s+1) := by
  have hm := free_card (adjNe hr.pair)
  have hd := pairPrice hs hn hk hno hr
  have h1 := splitStep (m:=n) (g:=s-1) (by omega)
  have h2 := splitStep (m:=n-1) (g:=s-1) (by omega)
  rw [show n-1-1=card (free u v) by omega] at h2
  have h3 := nextChoose (2*s-1)
  rw [show 2*s-1+1=2*s by omega] at h3
  unfold pairTarget at hk
  exact ⟨by omega,by omega,fun h => hno (pathAndPair hr.full hr.pair (by simp) h (by simp))⟩

end
end MixedForest
