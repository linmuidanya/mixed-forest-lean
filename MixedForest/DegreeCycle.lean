import MixedForest.ChosenHigh

/-! # The cycle degree test after prescribed color deletions -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem missesCycle (hf : ¬hasCycle G S (card S)) : circBelow G S (card S) := by
  intro P hp
  have hl : P.length ≤ card S := by
    rw [←cardList hp.2.1];exact cardMono hp.2.2.1
  exact Nat.lt_of_le_of_ne hl fun he => hf ⟨P,hp,he⟩

/-- First half of the Chvátal obstruction, with a nonempty low class
even if the minimum degree is zero. -/
theorem cycleObstruction (hm : 3 ≤ card S) (hf : ¬hasCycle G S (card S)) :
    ∃ i A, 2*i < card S ∧ i ≤ card A ∧ 0 < card A ∧ inside A S ∧
      ∀ x, A x → degreeIn G S x ≤ i := by
  have hc := missesCycle hf
  obtain ⟨H,hg,hh,hd⟩ := closureDegree hm hc
  obtain ⟨x,y,hx,hy,hn,hn',ho,hmax⟩ := maxMissing hm hh
  have hsum := hd _ _ hx hy hn hn'
  let A := fun z => S z ∧ z ≠ x ∧ ¬adj H x z
  have hA : card (without S x) = degreeIn H S x + card A := by
    apply partCardSplit (S:=neighbors (induced H S) x)
    · exact fun z hz ht => ht.2.2 (indAdj.mp hz).1
    intro z
    constructor
    · rintro ⟨hz,hne⟩
      by_cases h : adj H x z
      · exact .inl (indAdj.mpr ⟨h,hx,hz⟩)
      exact .inr ⟨hz,hne,h⟩
    · rintro (h|h)
      · exact ⟨(indAdj.mp h).2.2,(adjNe h).symm⟩
      exact ⟨h.1,h.2.1⟩
  have := removeOneCard hx

  have hyA : A y := ⟨hy,Ne.symm hn,hn'⟩
  have hp := removeOneCard hyA
  refine ⟨degreeIn H S y,A,by omega,by omega,by omega,fun _ h => h.1,?_⟩
  intro z hz
  have hl := hmax _ _ hx hz.1 hz.2.1.symm hz.2.2
  have := degreeMono (S:=S) (T:=S) (G:=G) (H:=H) (fun _ h => h) (fun e h _ => hg e h) z
  omega

theorem degreeBlocked {L : List Nat} (hr : rainbow c G) (hs : 3 ≤ card S)
    (hd : ∀ x, S x → d ≤ degreeIn G S x) (h1 : L.length ≤ 2) (h2 : 5 ≤ d)
    (hbase : card S ≤ 2*d) (hu : card S + L.length ≤ 2*d+1) (h5 : d=5 → card S + L.length ≤ 2*d) :
    hasCycle (EvenForest.discard c G L) S (card S) := by
  apply Classical.byContradiction; intro hn
  obtain ⟨i,A,hc,hi,ha,hA,hl⟩ := cycleObstruction hs hn
  have hG := minCharge hA (k:=d) (fun x hx => hd x (hA x hx))
  have hR := lowCharge hA hl
  have he := monoCount (H:=G) (G:=EvenForest.discard c G L) (fun _ h => h.1) (diffV S A)
  have hS := discardLoss hr S L
  have hB := discardLoss hr A L
  have hh : (d-i)*card A ≤ 2*L.length := by rw [Nat.sub_mul];omega
  have hsmall := Nat.mul_le_mul_left (d-i) hi
  have hp := Nat.mul_le_mul_left (d-i) (show 1≤card A from ha)
  by_cases h₀ : i≤1
  · by_cases h₁ : 2 ≤ card A
    · have := Nat.mul_le_mul_left (d-i) h₁; omega
    have hz := countCap G A
    rw [show card A=1 by omega,show chooseTwo 1=0 by decide] at hz
    rw [show card A=1 by omega,Nat.mul_one] at hG hR
    omega
  have hi' : i ≤ d := by omega
  have hb := Nat.mul_le_mul_left (d-i) (show 2≤i by omega)
  by_cases hw : d-i ≤ 1
  · have := Nat.mul_le_mul_right i (show 1 ≤ d-i by omega)
    omega
  have := Nat.mul_le_mul_right i (show 2 ≤ d-i by omega)
  omega


theorem oneSmallCycle {z : Fin n} (hs : 5 ≤ card S) (hh : card S ≤ 2*d)
    (h : ∀ u, S u → 2 ≤ degreeIn G S u)
    (he : ∀ u, S u → u ≠ z → d ≤ degreeIn G S u) :
    hasCycle G S (card S) := by
  apply Classical.byContradiction;intro hn
  obtain ⟨i,A,hc,hi,ha,hA,hl⟩ := cycleObstruction (by omega) hn
  obtain ⟨a,ha⟩ := cardPos ha
  have hb := h a (hA a ha)
  have hj := hl a ha
  obtain ⟨x,y,hx,hy,hne⟩ := twoVerts (A:=A) (by omega)
  by_cases hxz : x = z
  · have := he y (hA y hy) (by grind)
    have := hl y hy;omega
  have := he x (hA x hx) hxz
  have := hl x hx;omega

theorem awayDegree (G : Graph n) (hx : S x) (hy : S y) (hne : y ≠ x) :
    degreeIn G S y ≤ degreeIn G (without S x) y + 1 ∧
      (¬adj G x y → degreeIn G S y ≤ degreeIn G (without S x) y) := by
  have hh : inside (without (into G S y) x) (into G (without S x) y) :=
    fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  have hc := cardMono hh
  rw [←intoEq G hy,←intoEq G (show without S x y from ⟨hy,hne⟩)]
  by_cases ha : adj G x y
  · have := removeOneCard (show into G S y x from ⟨hx,adjSym ha⟩)
    exact ⟨by omega,fun h => (h ha).elim⟩
  have hl := cardMono (show inside (into G S y) (into G (without S x) y) from
    fun v hv => ⟨⟨hv.1,by intro he;subst v;exact ha (adjSym hv.2)⟩,hv.2⟩)
  exact ⟨by omega,fun _ => hl⟩

theorem pendantCycle (hs : 6 ≤ card S) (hh : card S ≤ 2*d+1) (hx : S x)
    (hl : degreeIn G S x = 1)
    (he : ∀ u, S u → u ≠ x → d ≤ degreeIn G S u) :
    hasCycle G (without S x) (card (without S x)) := by
  have h1 := removeOneCard hx
  rw [←intoEq G hx] at hl
  obtain ⟨a,ha⟩ := cardPos (S:=into G S x) (by omega)
  apply oneSmallCycle (d:=d) (z:=a) (by omega) (by omega)
  · intro u hu
    have := he _ hu.1 hu.2
    have := (awayDegree G hx hu.1 hu.2).1
    omega
  intro u hu hne
  exact Nat.le_trans (he _ hu.1 hu.2) ((awayDegree G hx hu.1 hu.2).2
    (fun had => hne (equalSingle ⟨hu.1,had⟩ ha (Nat.le_of_eq hl))))

theorem oneRooted (hs : 6 ≤ card S) (hh : card S ≤ 2*d)
    (hx : S x) (hl : 1 ≤ degreeIn G S x)
    (he : ∀ u, S u → u ≠ x → d ≤ degreeIn G S u) :
    ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.length = card S := by
  by_cases hz : degreeIn G S x = 1
  · have hc := pendantCycle hs (by omega) hx hz he
    rw [←intoEq G hx] at hl
    obtain ⟨a,ha,hxa⟩ := cardPos hl
    have hu := removeOneCard hx
    obtain ⟨P,hP,heq,hc⟩ := pathOrder hc
      (show without S x a from ⟨ha,(adjNe hxa).symm⟩) (l:=card (without S x)) (by omega) (by omega)
    have ho := pathPrepend (pathWiden hP (T:=S) (fun _ h => h.1)) heq hxa hx
      (fun h => (hP.2.2.1 _ h).2 rfl)
    exact ⟨_,ho,rfl,by simp [hc,hu]⟩
  have hp := oneSmallCycle (G:=G) (S:=S) (z:=x) (by omega) hh
    (by intro v hv;by_cases heq : v=x
        · subst v;omega
        · have := he v hv heq;omega) he
  exact pathOrder hp hx (by omega) (Nat.le_refl _)

end
end MixedForest
