import MixedForest.Border

/-! # Protecting a pair of centers by removing only their internal edges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {N D d : Nat}

theorem outsideMatching (hr : rainbow c G)
    (ha : ¬HasRainbowCopy c (3::J)) (hh : antiRamsey (card S) J < countIn G S) :
    ∃ L₀, LowMatching c G (outside S) L₀ := by
  let I := colors c (fun e => G e ∧ ¬endsIn S e)
  have hx (x y) (hn : ¬S x) (hg : adj G x y) : col c x y ∈ I := by
    obtain ⟨e,he,hg⟩ := hg
    exact (memColors _).mpr ⟨e,⟨hg,fun h => hn ((pairEnds he).1.elim (fun h' => h' ▸ h.1) (fun h' => h' ▸ h.2))⟩,eqCol _ he⟩
  have hi (e) (he : G e) (hs : endsIn S e) : c e ∉ I := by
    intro hn
    obtain ⟨f,⟨hf,hf'⟩,hc⟩ := (memColors _).mp hn
    have heq := repInject hr hf he hc
    subst f;exact hf' hs
  obtain ⟨ps,hp,hs,hc,hl⟩ := coalescedCopy (L₀:=I) hr (fun e _ he hs _ _ h _ => (hi e he hs h).elim) hh
  let L := (ps.flatMap pathEdges).map c
  refine ⟨I.filter (· ∈ L),?_,?_⟩
  · intro i j _ _ hi hj
    obtain ⟨hi,hi'⟩ := List.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := List.mem_filter.mp hj
    exact hl _ _ hi hj (of_decide_eq_true hi') (of_decide_eq_true hj')
  intro x y z ha' hb hd hne he hf
  apply Classical.byContradiction;intro hno
  have hy : col c y x ∉ L := fun h => hno (.inl (List.mem_filter.mpr ⟨hx y x hb he,decide_eq_true h⟩))
  have hz : col c y z ∉ L := fun h => hno (.inr (List.mem_filter.mpr ⟨hx y z hb hf,decide_eq_true h⟩))
  exact ha (tripleOff hp hc (fun h => ha' (hs x h)) (fun h => hb (hs y h)) (fun h => hd (hs z h))
    (by have := adjNe he;have := adjNe hf;simp;grind)
    (by rw [colSym];exact fun h => hne (spokeUnique hr he hf h)) (by rw [colSym];exact hy) hz)

theorem threeLow (hr : rainbow c G) (hs : spokeRule c G S)
    (hx : ¬S x) (hy : ¬S y) (hne : x≠y)
    (ha : 2≤card (into G S x)) (hb : 2≤card (into G S y)) : 3≤card S := by
  apply Nat.le_of_not_gt;intro hh
  have h1 (x) (h : 2≤card (into G S x)) (u) (hu : S u) : adj G x u := by
    have hi : inside (into G S x) S := fun _ h => h.1
    apply Classical.byContradiction;intro hn
    have := cardSubtract hi
    have := removeOneCard (X:=diffV S (into G S x)) (x:=u) ⟨hu,fun h => hn h.2⟩
    omega
  obtain ⟨a,b,h₁,h₂,h₃⟩ := twoVerts (A:=S) (Nat.le_trans ha (cardMono (fun _ h => h.1)))
  exact noDoubleOrigin hr hs hx hy hne h₁ h₂ h₃ (h1 x ha a h₁) (h1 x ha b h₂) (h1 y hb a h₁) (h1 y hb b h₂)

theorem Trial.border (ht : Trial c J N D) (hr : Balanced c G)
    (hd : 4≤d) (hl : Level c G (d-1)) (hs : S=upperRows G (d-1))
    (hu : J.sum+2 ≤ card S)
    (hp : ∀ u, J.sum ≤ u → u+4 ≤ n → antiRamsey u J+n+d ≤ UsesColors c+3)
    (hp' : ∀ u, J.sum ≤ u → u+5 ≤ n → antiRamsey u J+n+2*d ≤ UsesColors c+4) :
    ∃ B, Border G d S B := by
  let L := lowerRows G (d-1)
  have he : S=outside L := hs
  have hg := hl.spokes.edgeBound hr.full.1 hl.no (by have := ht.order;have := ht.host;omega)
  rw [repSize hr.full] at hg
  change UsesColors c ≤ countIn G (outside L) + (n - 1) at hg
  rw [←he] at hg
  have hx : card S+card L=n := by rw [he,Nat.add_comm];exact cardOutside L
  have hu' (v) (hv : S v) : d ≤ deg G v := by
    unfold upperRows outside lowerRows at hs;rw [hs] at hv;omega
  have hdeg (v) (hv : S v) (hn : degreeIn G S v+1<d) :
      2 ≤ card (into G L v) ∧ deg G v=d := by
    have hi := upperDegreeSplit G (S:=L) (a:=v) (he ▸ hv : outside L v)
    rw [←he] at hi
    have := hu' v hv
    refine ⟨by omega,?_⟩
    by_cases he' : deg G v=d
    · exact he'
    have hh := hr.atMostOne (a:=v) hl.spokes (T:=L) (fun _ h => h) (by
      intro x hx;unfold L lowerRows at hx;omega)
    omega
  let B := fun v => S v ∧ degreeIn G S v+1<d
  refine ⟨B,?_,hu',fun v hv h => Nat.le_of_not_gt (fun h' => h ⟨hv,h'⟩),?_⟩
  · apply Nat.le_of_not_gt;intro hh
    obtain ⟨x,y,⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩ := twoVerts (A:=B) hh
    have h₁ := (hdeg x hx hx').1
    have h₂ := (hdeg y hy hy').1
    have hxL : outside L x := he ▸ hx
    have hyL : outside L y := he ▸ hy
    have hz := threeLow hr.full.1 hl.spokes hxL hyL hne h₁ h₂
    change 3≤card L at hz
    let W := without (without S x) y
    have hw := removeOneCard hx
    have hw' := removeOneCard (X:=without S x) (x:=y) ⟨hy,Ne.symm hne⟩
    have hc := eraseCount G S x
    have hc' := eraseCount G (without S x) y
    have hmon := degreeMono (G:=G) (H:=G) (S:=without S x) (T:=S) (fun _ h => h.1) (fun _ h _ => h) y
    have hh := hp' (card W) (by unfold W;omega) (by unfold W;omega)
    obtain ⟨L₀,hm⟩ := outsideMatching (S:=W) hr.full.1 ht.avoid (by unfold W at *;omega)
    obtain ⟨a,b,⟨ha,ha'⟩,⟨hb,hb'⟩,hn⟩ := twoVerts h₁
    obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,hn'⟩ := twoVerts h₂
    have hi : inside L (outside W) := by
      intro t ht hwt;exact (show outside L t by exact he ▸ hwt.1.1) ht
    have hx' : outside W x := fun h => h.1.2 rfl
    have hy' : outside W y := fun h => h.2 rfl
    have eq (a b) (ha : L a) (hb : L b) (hax : adj G x a) (hby : adj G y b)
        (ha' : col c x a∈L₀) (hb' : col c y b∈L₀) : False := by
      have h := hm.single _ _ (lowColor c hx' (hi a ha) (adjNe hax))
        (lowColor c hy' (hi b hb) (adjNe hby)) ha' hb'
      exact crossColors hr.full.1 hxL hyL ha hb hne hax hby h
    rcases hm.spare _ _ _ (hi a ha) hx' (hi b hb) hn ha' hb' with h|h <;>
      rcases hm.spare _ _ _ (hi u hu) hy' (hi v hv) hn' hu' hv' with g|g
    · exact eq _ _ ha hu ha' hu' h g
    · exact eq _ _ ha hv ha' hv' h g
    · exact eq _ _ hb hu hb' hu' h g
    exact eq _ _ hb hv hb' hv' h g
  intro x hx
  apply Nat.le_of_not_gt;intro hh
  obtain ⟨h₁,h₂⟩ := hdeg x hx (by omega)
  have h₃ := upperDegreeSplit G (S:=L) (a:=x) (he ▸ hx : outside L x)
  rw [←he] at h₃
  have hm := cardMono (show inside (into G L x) L from fun _ h => h.1)
  have hw := removeOneCard hx
  have hc := eraseCount G S x
  have hh := hp (card (without S x)) (by omega) (by omega)
  obtain ⟨L₀,hM⟩ := outsideMatching (S:=without S x) hr.full.1 ht.avoid (by omega)
  have hi : inside L (outside (without S x)) := by
    intro v hv hv';exact (show outside L v by exact he ▸ hv'.1) hv
  have := (hM.loss hr.full.1 (x:=x) (fun h => h.2 rfl) hi).1
  omega

end
end MixedForest
