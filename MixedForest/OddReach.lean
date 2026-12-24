import MixedForest.PreferRoot

/-! # Two outward extensions in an odd-order component -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {N d D l : Nat}

/-- Two ends with neighbors outside the set give two more vertices.
A common neighbor closes a cycle, which must extend in its component. -/
theorem pathTerm.both (ht : pathTerm G S x l y) (hc : connected G S)
    (hs : l+2 ≤ card S)
    (hx : degreeIn G S x < deg G x) (hy : degreeIn G S y < deg G y) :
    hasPath G (allV n) (l+2) := by
  obtain ⟨p,hp',ha⟩ := externalNeighbor ht.flip.mem hx
  obtain ⟨q,hq',hb⟩ := externalNeighbor ht.mem hy
  obtain ⟨A,hA,hx'⟩ := componentAt G (S:=allV n) (x:=x) trivial
  have hi := contain hA hc (fun _ _ => trivial) ht.flip.mem hx'
  have hpA := hA.2.2 _ _ hx' trivial ha
  have hqA := hA.2.2 _ _ (hi _ ht.mem) trivial hb
  obtain ⟨P,hP,hh,hh',rfl⟩ := ht
  have h₁ := pathPrepend (pathWiden hP hi) hh (adjSym ha) hpA (fun h => hp' (hP.2.2.1 _ h))
  have h₂ : (p::P).getLast?=some y := (List.getLast?_cons_of_ne_nil hP.1).trans hh'
  by_cases he : p=q
  · subst q
    apply Classical.byContradiction;intro hn
    have hm : longest G A (p::P) := by
      refine ⟨h₁,?_⟩
      intro Q hQ
      exact Nat.le_of_not_gt fun h => hn (pathLengthDown
        (pathWiden hQ (T:=allV n) (fun _ _ => trivial)) (by omega) (by simp at h;omega))
    have := longestSpans hA.2.1 hm rfl h₂ hb
    have := cardMono hi
    simp only [List.length_cons] at *;omega
  have hhq : q∉p::P := fun h => (List.mem_cons.mp h).elim (Ne.symm he)
    fun hv => hq' (hP.2.2.1 _ hv)
  exact ⟨_,pathWiden (pathSnoc h₁ h₂ hb hqA hhq) (fun _ _ => trivial),by simp⟩

theorem longComponentOdd (hc : connected G S) (hs : 2*d+1 ≤ card S)
    (he : ∀ v, S v → T v → card T < degreeIn G S v)
    (hd : ∀ v, S v → ¬T v → d ≤ degreeIn G S v+1 ∧ d ≤ deg G v) :
    hasPath G (allV n) (2*d+1) := by
  obtain ⟨a,ha⟩ := hc.1
  obtain ⟨x,y,l,ht,hm,hx,hy⟩ := regularEnds ha he
  by_cases hl : 2*d+1≤l
  · obtain ⟨P,hp,he'⟩ := ht.copyLen (by omega : 0<2*d+1) hl
    exact ⟨P,pathWiden hp (fun _ _ => trivial),he'⟩
  have h3 := sumOrSpans hc ht hm (by omega)
  have h4 := hd _ ht.flip.mem hx
  have h5 := hd _ ht.mem hy
  by_cases h : l=2*d
  · apply Classical.byContradiction;intro hn
    have := noLongerEnd hn ht (by omega)
    have := noLongerEnd hn ht.flip (by omega)
    omega
  rw [show 2*d+1=l+2 by omega]
  exact ht.both hc (by omega) (by omega) (by omega)

theorem Trial.oddNeighbor (h : Trial c J N D) (hb : Balanced c G)
    (hd : 4 ≤ d) (hs : N=2*d+1) (hD : N+2*d ≤ D+4)
    (hv : deg G v + 1=N) (hx : adj G v x) (hy : adj G v y)
    (he : x ≠ y) (h1 : deg G x < d) (h2 : deg G y ≤ d) : False := by
  rcases forkOrTriangle hb.full.1 hx hy he with hvd|hxy|hyx
  · have := h.spokes hb.full hvd (adjSym hx) hy
    omega
  · obtain ⟨R,hr⟩ := makeMove hb.full hx hy he hxy
    have := (hr.bound hb).1;omega
  obtain ⟨R,hr⟩ := makeMove hb.full hy hx he.symm ((colSym c _ _).trans hyx)
  have := (hr.bound hb).1;omega


theorem Trial.oddNoWeak (h : Trial c J N D) (hb : Balanced c G)
    (hd : 4 ≤ d) (hs : N=2*d+1) (hD : N+2*d ≤ D+4)
    (hv : deg G v + 1=N) (hx : adj G v p) (hy : adj G v q)
    (he : p ≠ q) (h1 : deg G p=d) (h2 : deg G q=d)
    (ha : weakHigh G (lowerRows G (d-1)) a) :
    v ≠ a ∧ ¬adj G v a := by
  have hs' := h.spokeRuleAt hb.full (d:=d-1) (by omega)
  obtain ⟨R,x,y,hm,hr,hda,hdx,hdy⟩ := highSwap hb hs' (by omega) ha
  have hv' : v ≠ a := by intro h;subst a;omega
  refine ⟨hv',?_⟩
  intro hadj
  have hn : v ≠ x := by intro h;subst x;omega
  have hn' : v ≠ y := by intro h;subst y;omega
  have hadj' := hm.keep hn (by intro e;subst x;omega) hadj
  obtain ⟨z,hz,hz',hz''⟩ : ∃ z, a ≠ z ∧ adj G v z ∧ deg G z=d := by
    by_cases ha : a=p
    · exact ⟨q,by grind,hy,h2⟩
    exact ⟨p,ha,hx,h1⟩
  have h1' := hm.shift.1
  have h2' := hm.shift.2.2 v hv' hn'
  have h3' := hm.shift.2.2 z hz.symm (by intro e;subst y;omega)
  exact h.oddNeighbor hr hd hs hD (by omega) hadj'
    (hm.keep hn (by intro e;subst x;omega) hz') hz (by omega) (by omega)


theorem Trial.oddSpokes (h : Trial c J N D) (hb : Balanced c G)
    (hd : 4 ≤ d) (hs : N=2*d+1) (hD : N+2*d ≤ D+4) (hN : n≤N+3) :
    spokeRule c G (lowerRows G d) := by
  intro v x y hx hy hxy h1 h2
  rcases forkOrTriangle hb.full.1 h1 h2 hxy with hvd|h'
  · have hf := h.spokes hb.full hvd (adjSym h1) h2
    have h3 := h.degree hb.full v
    unfold lowerRows at hx hy
    have hv : deg G v+1=N := by omega
    have hx' : deg G x=d := by omega
    have hy' : deg G y=d := by omega
    let L := lowerRows G (d-1)
    let U := outside L
    let T := weakHigh G L
    have hn : inside (neighbors G v) U := by
      intro z hz he
      change deg G z ≤ d-1 at he
      exact h.oddNeighbor hb hd hs hD hv hz h1 (by intro hh;subst z;omega) (by omega) hx
    have hv' : U v := by unfold U outside L lowerRows;omega
    have hw : ∀ a, T a → v ≠ a ∧ ¬adj G v a :=
      fun _ ht => h.oddNoWeak hb hd hs hD hv h1 h2 hxy hx' hy' ht
    have hi : inside T U := fun _ ht => ht.1
    have hu := activeCount hv' hn hi (fun ht => (hw _ ht).1 rfl) (fun _ ht => (hw _ ht).2)
    have hcard : card L + card U = n := cardOutside _
    have hcap : card T + card L ≤ 3 := by omega
    obtain ⟨B,hB,hvB⟩ := componentAt G hv'
    have hdeg : deg G v ≤ degreeIn G B v := by
      rw [componentDegree hB hvB]
      exact cardMono (fun _ h => indAdj.mpr ⟨h,hv',hn _ h⟩)
    have := usualBound (G:=G) hvB
    exfalso
    apply h.noPath hb.full
    rw [hs]
    apply longComponentOdd (T:=T) hB.2.1 (by omega)
    · intro a ha ht
      rw [componentDegree hB ha]
      have hd' : d ≤ deg G a := by have := hB.1 a ha;unfold U outside L lowerRows at this;omega
      have h1 := upperDegreeSplit G (S:=L) (hB.1 a ha)
      change deg G a=degreeIn G U a + _ at h1
      have := intoCap G L a;omega
    intro a ha ht
    rw [componentDegree hB ha]
    have hd' : d ≤ deg G a := by have := hB.1 a ha;unfold U outside L lowerRows at this;omega
    have h1 := upperDegreeSplit G (S:=L) (hB.1 a ha)
    change deg G a=degreeIn G U a + _ at h1
    have : card (into G L a) < 2 := Nat.lt_of_not_ge fun h' => ht ⟨hB.1 a ha,h'⟩
    omega
  exact h'

end
end MixedForest
