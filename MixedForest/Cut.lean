import MixedForest.Covered

/-! # Deleting vertices, forbidding colors, and joining high-degree vertices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B : VSet n} {a d : Nat}

theorem cardSubtract (ha : inside A S) : card A + card (diffV S A) = card S :=
  (partCardSplit (S:=A) (V:=diffV S A) (U:=S) (fun _ h hh => hh.2 h)
    (by intro x; unfold diffV;have := ha x;grind)).symm

theorem cardAfter (A B : VSet n) : card A ≤ card (diffV A B) + card B := by
  let J : VSet n := fun v => A v ∧ B v
  have he : card A = card (diffV A B) + card J :=
    partCardSplit (fun _ h hh => h.2 hh.2) (by intro;unfold J diffV;grind)
  exact Nat.le_trans (Nat.le_of_eq he) (Nat.add_le_add_left (cardMono (fun _ h => h.2)) _)

theorem cardJoin (A B : VSet n) : card (unionV A B) ≤ card A + card B := by
  have h := cardAfter (unionV A B) B
  exact Nat.le_trans h (Nat.add_le_add_right
    (cardMono (fun _ hv => hv.1.resolve_right hv.2)) _)

theorem degreeAfter (G : Graph n) (hx : S x) :
    deg G x ≤ degreeIn G S x + card (outside S) := by
  have h := cardAfter (neighbors G x) (outside S)
  exact Nat.le_trans h (Nat.add_le_add_right (cardMono
    (fun _ hv => indAdj.mpr ⟨hv.1,hx,Classical.byContradiction hv.2⟩)) _)

theorem degreeBan (hr : rainbow c G) (x : Fin n) (L : List Nat) :
    deg G x ≤ deg (EvenForest.discard c G L) x + L.length := by
  rw [← incidentSize,← incidentSize]
  let H : Graph n := fun e => G e ∧ incident e x
  have hf : rainbow c H := rainbowSub hr (fun _ h => h.1)
  have ht := discardLoss hf (allV n) L
  rw [countAllEdges,countAllEdges] at ht
  exact Nat.le_trans ht (Nat.add_le_add_right
    (monoSize fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) _)

theorem eraseMany (ha : inside A S) (hd : ∀ x, A x → degreeIn G S x ≤ d) :
    countIn G S ≤ countIn G (diffV S A) + card A * d := by
  generalize he : card A = t
  induction t generalizing S A with
  | zero =>
    have h : diffV S A = S := by
      funext x
      exact propext ⟨fun h => h.1,fun hs => ⟨hs,fun hx => by
        have := removeOneCard (X:=A) hx; omega⟩⟩
    simp [h]
  | succ t ih =>
    obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
    have h0 := removeOneCard hx
    have h1 := ih (A:=without A x) (S:=without S x) (fun _ h => ⟨ha _ h.1,h.2⟩)
      (fun z hz => Nat.le_trans (degreeMono (fun _ h => h.1) (fun _ h _ => h) z) (hd z hz.1))
      (by omega)
    have h2 : diffV (without S x) (without A x) = diffV S A := by
      funext y; apply propext;unfold diffV without;grind
    rw [h2] at h1
    rw [eraseCount G S x,Nat.succ_mul]
    have := hd x hx
    omega

theorem removeCost (hd : ∀ x, A x → deg G x ≤ d) :
    size G ≤ countIn G (outside A) + card A * d := by
  have h := eraseMany (G:=G) (S:=allV n) (A:=A) (d:=d) (fun _ _ => trivial)
    (by intro v hv;rw [degreeIn,inducedUniverse];exact hd v hv)
  rw [countAllEdges,show diffV (allV n) A = outside A by
    funext;apply propext;simp [diffV,allV,outside]] at h
  exact h

theorem commonOutside (A : VSet n)
    (h : card S + card A < degreeIn G S x + degreeIn G S y) :
    ∃ z, S z ∧ ¬A z ∧ adj G x z ∧ adj G y z := by
  apply Classical.byContradiction
  intro hn
  let X := neighbors (induced G S) x
  let Y := neighbors (induced G S) y
  have ha : apart X (diffV Y A) :=
    fun z hx hy => hn ⟨z,(indAdj.mp hx).2.2,hy.2,(indAdj.mp hx).1,(indAdj.mp hy.1).1⟩
  have ht := disjointCard ha (B:=S) (fun _ h => (indAdj.mp h).2.2)
    (fun _ h => (indAdj.mp h.1).2.2)
  have := cardAfter Y A
  change card S + card A < card X + card Y at h
  omega

/-- Choose a chain starting at a specified side, with an unused row
between consecutive high vertices and a final unused row. -/
theorem hubChain (hg : inside A S)
    (hd : ∀ x y, A x → A y →
      card S + card A + 2*a ≤ degreeIn G S x + degreeIn G S y)
    (hb : inside B A) (ha : 1 ≤ a) (hc : a ≤ card B) :
    ∃ P x, pathOn G S P ∧ P.head? = some x ∧ B x ∧ P.length = 2*a ∧
      ∀ v ∈ P, A v → B v := by
  induction a generalizing B with
  | zero => omega
  | succ a ih =>
    obtain ⟨x,hx⟩ := cardPos (S:=B) (by omega)
    have hax := hb _ hx
    have hs := hg _ hax
    by_cases hz : a = 0
    · have ht := hd x x hax hax
      obtain ⟨z,hz',hn,hxz,_⟩ := commonOutside (G:=G) (S:=S) (x:=x) (y:=x) A (by omega)
      have hp := pathPrepend (pathSingleton G hz') rfl hxz hs (by simp [adjNe hxz])
      exact ⟨_,x,hp,rfl,hx,by simp [hz],by simp; grind⟩
    have h1 := removeOneCard hx
    obtain ⟨Q,y,hq,hy,hy',hl,hm⟩ := ih
      (fun u v hu hv => by have := hd _ _ hu hv;omega)
      (B:=without B x) (fun _ h => hb _ h.1) (by omega) (by omega)
    have hn : x ∉ Q := fun h => (hm _ h hax).2 rfl
    have ht := hd x y hax (hb _ hy'.1)
    have h2 := cardJoin A (verts Q)
    rw [cardList hq.2.1] at h2
    obtain ⟨z,hz',hnz,hxz,hyz⟩ := commonOutside (G:=G) (S:=S) (x:=x) (y:=y)
      (unionV A (verts Q)) (by omega)
    have hzQ : z ∉ Q := fun h => hnz (.inr h)
    have hzA : ¬A z := fun h => hnz (.inl h)
    have hp := pathPrepend (pathPrepend hq hy (adjSym hyz) hz' hzQ)
      rfl hxz hs (by simp [adjNe hxz,hn])
    refine ⟨_,x,hp,rfl,hx,by simp [hl];omega,?_⟩
    intro v hv hav
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hx
    rcases List.mem_cons.mp hv with rfl|hv
    · exact (hzA hav).elim
    exact (hm v hv hav).1

theorem highPath (hg : inside A S) (ha : 1 ≤ a) (hc : a ≤ card A)
    (hd : ∀ x y, A x → A y →
      card S + card A + 2*a ≤ degreeIn G S x + degreeIn G S y) :
    hasPath G S (2*a+1) := by
  obtain ⟨P,x,hp,hh,hx,hl,_⟩ := hubChain hg hd (fun _ h => h) ha hc
  have ht := hd x x hx hx
  have hP := cardList hp.2.1
  obtain ⟨z,hz,hn,hxz,_⟩ := commonOutside (G:=G) (S:=S) (x:=x) (y:=x) (verts P)
    (by omega)
  exact ⟨_,pathPrepend hp hh (adjSym hxz) hz hn,by simp [hl]⟩

end
end MixedForest
