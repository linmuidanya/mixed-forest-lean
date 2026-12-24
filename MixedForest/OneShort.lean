import MixedForest.Ends

/-! # The one-color shortfall at the first degree level -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {N D d l : Nat}

theorem Move.keep (h : Move c G R a x y) (ha : v ≠ x) (hb : u ≠ x)
    (he : adj G v u) : adj R v u := by
  let T := verts [v,u]
  have hd : [v,u].Nodup := by simp [adjNe he]
  have h1 : chooseTwo (card T) ≤ countIn R T := by
    rw [h.exactCut _ (by simp [T,verts,ha.symm,hb.symm])]
    rw [show card T=2 from cardList hd]
    exact edgePos he (by simp [T,verts]) (by simp [T,verts])
  exact adjClique (cliqueOfEdges h1) (by simp [T,verts]) (by simp [T,verts]) (adjNe he)

/-- If two low vertices see two high origins, their host edge would
require two different representative colors. -/
theorem differentOrigins (hr : rainbow c G) (_ha : ¬S a) (hb : ¬S b)
    (hne : a ≠ b) (hx : S x) (_hy : S y) (he : adj G a x) (hf : adj G b y) :
    col c a x ≠ col c b y := by
  obtain ⟨g,h1,h2⟩ := he
  have hw : endsIn (without (allV n) b) g :=
    edgeEnds h1 ⟨trivial,hne⟩ ⟨trivial,by grind⟩
  rw [←eqCol c h1]
  exact absentAway hr hf (fun h => h.2 rfl) h2 hw

theorem noDoubleOrigin (hr : rainbow c G) (hs : spokeRule c G S)
    (ha : ¬ S a) (hb : ¬ S b) (hne : a ≠ b) (hx : S x) (hy : S y) (hxy : x ≠ y)
    (h1 : adj G a x) (h2 : adj G a y) (h3 : adj G b x) (h4 : adj G b y) : False := by
  have := differentOrigins hr ha hb hne hx hx h1 h3
  have := differentOrigins hr ha hb hne hx hy h1 h4
  have := differentOrigins hr ha hb hne hy hx h2 h3
  have := differentOrigins hr ha hb hne hy hy h2 h4
  have := hs _ _ _ hx hy hxy h1 h2
  have := hs _ _ _ hx hy hxy h3 h4
  grind

def weakHigh (G : Graph n) (S : VSet n) : VSet n :=
  fun a => ¬ S a ∧ 2 ≤ card (into G S a)

theorem weakSizeGuard (hr : rainbow c G) (hs : spokeRule c G S)
    (ha : weakHigh G S a) (hb : weakHigh G S b) (hne : a ≠ b) :
    card (into G S a) < card S := by
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts hb.2
  exact noDoubleOrigin hr hs ha.1 hb.1 hne hx.1 hy.1 hxy
    (intoFull hh hx.1) (intoFull hh hy.1) hx.2 hy.2

theorem Trial.noPath (h : Trial c J N D) (hr : rep c G) :
    ¬hasPath G (allV n) N := by
  intro hp
  apply h.avoid
  refine Packs.rainbowCopy (S:=allV n) ?_ hr
  exact Packs.fromLong (F:=3::J) hp (by simp;omega) (by have := h.order; simp;omega)

theorem Trial.nearHigh (h : Trial c J N D) (hb : Balanced c G)
    (hd : 5 ≤ d) (hs : N=2*d) (hD : N+2*d ≤ D+4)
    (hv : deg G v + 1=N) (hx : adj G v x) (hy : adj G v y)
    (he : x ≠ y) (h1 : deg G x < d) (h2 : deg G y ≤ d) : False := by
  rcases forkOrTriangle hb.full.1 hx hy he with hvd|hxy|hyx
  · have := h.spokes hb.full hvd (adjSym hx) hy
    omega
  · obtain ⟨R,hr⟩ := makeMove hb.full hx hy he hxy
    have := (hr.bound hb).1;omega
  obtain ⟨R,hr⟩ := makeMove hb.full hy hx he.symm ((colSym c _ _).trans hyx)
  have := (hr.bound hb).1;omega


theorem highSwap (h : Balanced c G)
    (hs : spokeRule c G (lowerRows G (d-1))) (hd : 1 ≤ d)
    (ha : weakHigh G (lowerRows G (d-1)) a) :
    ∃ R x y, Move c G R a x y ∧ Balanced c R ∧
      deg G a=d ∧ deg G x < d ∧ deg G y < d := by
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts ha.2
  have h1 := ha.1
  have h2 := hx.1
  have h3 := hy.1
  unfold lowerRows at h1 h2 h3
  rcases moveSome h.full hs hx.2 hy.2 hx.1 hy.1 hxy with ⟨R,hr⟩|⟨R,hr⟩
  · obtain ⟨h4,h5⟩ := hr.bound h
    exact ⟨R,x,y,hr,h5 (by omega),by omega,by omega,by omega⟩
  obtain ⟨h4,h5⟩ := hr.bound h
  exact ⟨R,y,x,hr,h5 (by omega),by omega,by omega,by omega⟩

theorem Trial.weakNonadjacent (h : Trial c J N D) (hb : Balanced c G)
    (hd : 5 ≤ d) (hs : N=2*d) (hD : N+2*d ≤ D+4)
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
  exact h.nearHigh hr hd hs hD (by omega) hadj'
    (hm.keep hn (by intro e;subst x;omega) hz') hz (by omega) (by omega)

theorem activeCount (hv : U v) (hn : inside (neighbors G v) U)
    (he : inside T U) (hxe : ¬T v) (ha : ∀ y, T y → ¬adj G v y) :
    deg G v + 1 + card T ≤ card U := by
  have hh := disjointCard (S:=neighbors G v) (B:=without U v) (T:=T)
    (fun _ h h' => ha _ h' h) (fun _ h => ⟨hn _ h,(adjNe h).symm⟩) (fun _ h => ⟨he _ h,by grind⟩)

  have := removeOneCard hv
  unfold deg;omega


theorem intoEq (G : Graph n) (hx : S x) : card (into G S x) = degreeIn G S x := by
  apply congrArg card
  funext y
  apply propext
  unfold neighbors into
  rw [indAdj];grind

theorem largeOrigin (hd : 5 ≤ d) (hu : ∀ a, U a → d ≤ deg G a)
    (hv : U v) (hn : inside (neighbors G v) U) (hl : deg G v+1=2*d)
    (he : ∀ a, U a → T a → card T < degreeIn G U a)
    (ht : ∀ a, U a → ¬T a → d-1 ≤ degreeIn G U a) :
    hasPath G (allV n) (2*d) := by
  obtain ⟨B,hb,hv'⟩ := componentAt G hv
  have hdeg : deg G v ≤ degreeIn G B v := by
    rw [componentDegree hb hv']
    exact cardMono (fun _ h => indAdj.mpr ⟨h,hv,hn _ h⟩)
  have := usualBound (G:=G) hv'
  apply longComponent (d:=d-1) (S:=B) (T:=T) (by omega) hb.2.1 (by omega) (by omega)
  · intro a ha h
    rw [componentDegree hb ha]
    exact he _ (hb.1 _ ha) h
  intro a ha h
  rw [componentDegree hb ha]
  have := hu _ (hb.1 _ ha)
  exact ⟨ht _ (hb.1 _ ha) h,by omega⟩

theorem largeOriginTight (hr : rainbow c G) (hd : 5 ≤ d)
    (hs : spokeRule c G S) (hu : ∀ a, ¬ S a → d ≤ deg G a)
    (hv : ¬ S v) (hn : inside (neighbors G v) (outside S)) (hl : deg G v+1=2*d)
    (hsize : n ≤ 2*d+5)
    (hweak : ∀ a, weakHigh G S a → v ≠ a ∧ ¬adj G v a) :
    hasPath G (allV n) (2*d) := by
  let U := outside S
  let T := weakHigh G S
  have hi : inside T U := fun _ h => h.1
  have hb : deg G v+1+card T ≤ card U :=
    activeCount hv hn hi (fun h => (hweak _ h).1 rfl) (fun _ h => (hweak _ h).2)
  have h1 : card S + card U = n := cardOutside _
  have h2 : card T + card S ≤ 5 := by omega
  have hU (a : Fin n) (ha : U a) (ht : ¬T a) : d-1 ≤ degreeIn G U a := by
    have := hu a ha
    have h3 : card (into G S a) < 2 := Nat.lt_of_not_ge (fun h => ht ⟨ha,h⟩)
    have h4 : deg G a = degreeIn G U a + card (into G S a) := upperDegreeSplit G ha
    omega
  by_cases hh : ∀ a, U a → T a → card T < degreeIn G U a
  · exact largeOrigin hd hu hv hn hl hh hU
  obtain ⟨a,ha,hat,he⟩ : ∃ a, U a ∧ T a ∧ degreeIn G U a ≤ card T := by
    exact Classical.byContradiction fun h => hh fun a ha ht =>
      Nat.lt_of_not_ge (fun h' => h ⟨a,ha,ht,h'⟩)
  have h3 : deg G a = degreeIn G U a + card (into G S a) := upperDegreeSplit G ha
  have h4 := hu a ha
  have h5 := intoCap G S a
  have h6 : ∀ b, T b → b=a := by
    intro b h
    exact Classical.byContradiction fun h' => by
      have := weakSizeGuard hr hs hat h (Ne.symm h')
      omega
  have h7 : card T ≤ 1 := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts h
    exact hxy ((h6 x hx).trans (h6 y hy).symm)
  have ht : card (into G U a) ≤ 1 := by rw [intoEq G ha];omega
  obtain ⟨hva,ha'⟩ := hweak _ hat
  apply largeOrigin (U:=without U a) (T:=into G U a) hd
    (fun _ h => hu _ h.1) ⟨hv,hva⟩ (fun z hz => ⟨hn _ hz,fun h => ha' (h ▸ hz)⟩) hl
  · intro z hz _
    have := hU _ hz.1 (fun h => hz.2 (h6 _ h))
    have h9 := eraseDegree G ha hz.1 hz.2
    split at h9 <;> omega
  intro z hz h
  have h8 := hU _ hz.1 (fun h => hz.2 (h6 _ h))
  have h9 := eraseDegree G ha hz.1 hz.2
  rw [ite_eq_right (show ¬adj G a z from fun hh => h ⟨hz.1,hh⟩)] at h9
  omega


theorem Trial.spokeRuleShort (h : Trial c J N D) (hb : Balanced c G)
    (hd : 5 ≤ d) (hs : N=2*d) (hD : N+2*d ≤ D+4)
    (hN : n ≤ N+5) : spokeRule c G (lowerRows G d) := by
  intro v x y hx hy hxy h1 h2
  rcases forkOrTriangle hb.full.1 h1 h2 hxy with hvd|h'
  · have hf := h.spokes hb.full hvd (adjSym h1) h2
    have h3 := h.degree hb.full v
    unfold lowerRows at hx hy
    have hv : deg G v + 1=N := by omega
    have hx' : deg G x=d := by omega
    have hy' : deg G y=d := by omega
    exfalso
    apply h.noPath hb.full
    rw [hs]
    apply largeOriginTight (v:=v) (S:=lowerRows G (d-1)) hb.full.1 hd
      (h.spokeRuleAt hb.full (by omega)) (by unfold lowerRows;intros;omega)
      (by unfold lowerRows;omega) _ (by omega) (by omega)
      (fun _ => h.weakNonadjacent hb hd hs hD hv h1 h2 hxy hx' hy')
    intro z hz he
    unfold lowerRows at he
    exact h.nearHigh hb hd hs hD hv hz h1 (by intro hh;subst z;omega) (by omega) hx
  exact h'

end
end MixedForest
