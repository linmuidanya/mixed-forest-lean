import MixedForest.Scale

/-! # Adding an odd path to a rainbow predecessor
This reduction keeps the original complete coloring for the predecessor.
Only the new path is required to lie in a chosen representative.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {a g t c₀ : Nat} {A B : VSet n} {L : List Nat}

theorem smallDegreeStep (h : Scale a g t n) (hG : size G = splitValue n (a+g) + c₀)
    (hr : rainbow c G) (hs : card (outside S) ≤ 20*a)
    (hd : ∀ x, S x → degreeIn G S x < g + stepDegree n)
    (hb : inside B S) (ht : card B = t) (hl : L.length ≤ t) :
    hasPath (EvenForest.discard c G L) (outside B) (2*a+1) := by
  apply Classical.byContradiction
  intro hno
  have hD (x : Fin n) (hx : B x) :
      deg G x ≤ g + stepDegree n + card (outside S) :=
    Nat.le_trans (degreeAfter G (hb x hx))
      (Nat.add_le_add_right (Nat.le_of_lt (hd x (hb x hx))) _)
  have h1 := removeCost hD
  rw [ht] at h1
  have h2 := discardLoss hr (outside B) L
  have h3 := egPathBound (G:=EvenForest.discard c G L) (S:=outside B) (k:=2*a)
    fun _ hp => Nat.le_of_not_gt (fun hx => hno (pathLengthDown hp (by omega) hx))
  have h4 := cardOutside B
  have h5 := Nat.mul_le_mul_left (2*a) (show card (outside B) ≤ n by omega)
  have h6 := splitExact h.main.2.1
  rw [Nat.add_mul] at h6
  rw [Nat.mul_assoc 2 a n] at h5
  have h7 := h.lowMargin hs
  omega

theorem meetRow (G : Graph n) (A : VSet n) (hx : ¬A x) :
    deg (fun e => G e ∧ meets A e) x ≤ card A := by
  apply cardMono
  rintro y ⟨e,he,_,hm⟩
  have := pairVertices he
  unfold meets at hm
  grind

theorem coverLoss (hr : rainbow c G) (ha : 1 ≤ a) (hab : apart A B)
    (hb : card B = t) (hl : L.length ≤ t)
    (hno : ¬hasPath (EvenForest.discard c G L) (outside B) (2*a+1)) :
    size (fun e => G e ∧ meets A e) ≤ (a-1)*n + a*card A + t*card A + t := by
  let H : Graph n := fun e => G e ∧ meets A e
  have h1 : size H ≤ countIn H (outside B) + t*card A := by
    rw [←hb]
    exact removeCost (fun x hx => meetRow G A (fun h => hab _ h hx))
  have h2 := discardLoss (rainbowSub hr (H:=H) (fun _ h => h.1)) (outside B) L
  have hn : ¬hasPath (EvenForest.discard c H L) (outside B) (2*a+1) := by
    rintro ⟨P,hp,hL⟩
    exact hno ⟨P,pathLift hp (fun _ h => ⟨h.1.1,h.2⟩),hL⟩
  have h3 := coveredPathCap ha hn (A:=A) hab (fun _ h => h.1.1.2)
  have h4 := cardOutside B
  have h5 := Nat.mul_le_mul_left (a-1) (show card (outside B) ≤ n by omega)
  change size H ≤ _
  omega

theorem blockedStep (h : Scale a g t n) (hG : size G = splitValue n (a+g) + c₀)
    (hr : rainbow c G) (hp : Pruned G g c₀ (stepDegree n) S)
    (hs : card (outside S) ≤ 20*a) (hx : S x)
    (hf : countIn G (without S x) < splitValue (card (without S x)) g + c₀)
    (hb : inside B S) (ht : card B = t) (hl : L.length ≤ t) :
    hasPath (EvenForest.discard c G L) (outside B) (2*a+1) := by
  obtain ⟨ha,he⟩ := pruneBlocked hx hG h.main.2.1 hf
  have hsub : inside (outside S) (outside B) := fun z hz h => hz (hb _ h)
  by_cases hd : 4 * degreeIn G S x ≤ 3*n
  · apply Classical.byContradiction
    intro hn
    have hloss := coverLoss hr h.odd (A:=outside S) hsub ht hl hn
    have hm := h.highMargin hs hd
    have heq : (a-1)*n+n = a*n := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h.odd)]
    omega
  have hdeg (y : Fin n) (hy : outside S y) :
      degreeIn G S x ≤ degreeIn (EvenForest.discard c G L) (outside B) y + 2*t := by
    have h0 : card (outside (outside B)) = t := by
      rw [show outside (outside B) = B by funext;apply propext;simp [outside],ht]
    have h1 := hp.ordered y x hy hx
    have h2 := degreeBan hr y L
    have h3 := degreeAfter (EvenForest.discard c G L) (hsub y hy)
    omega
  apply highPath hsub h.odd ha
  intro y z hy hz
  have h1 := hdeg y hy
  have h2 := hdeg z hz
  have h3 := h.commonMargin hs (Nat.lt_of_not_ge hd)
  have := cardOutside B
  omega

/-- The induction interval is transported to the actual remaining host order.
The hypothesis concerns only a smaller forest, never the target. -/
theorem addOddFar (h : Scale a g J.sum n) (hc : 1 ≤ c₀)
    (hp : ∀ y, far J.sum y → antiRamsey y J < splitValue y g + c₀) :
    antiRamsey n ((2*a+1) :: J) < splitValue n (a+g) + c₀ := by
  let K := splitValue n (a+g) + c₀
  have hk : 1 ≤ K := by unfold K;omega
  suffices antiRamsey n ((2*a+1) :: J) ≤ K-1 by unfold K at *;omega
  apply arBound.mpr
  intro d hn
  apply Nat.le_of_not_gt
  intro hbig
  obtain ⟨f,hf,hno⟩ := mergeColors hn hk (by omega)
  obtain ⟨G,hG⟩ := getRep (f ∘ d)
  have he := (repSize hG).trans hf
  obtain ⟨S,ht,hs,hstop⟩ := prunedSet G he h.main.2.2 h.main.2.1
  have hfar := (h.after hs).1
  rw [show n - card (outside S) = card S by have := cardOutside S;omega] at hfar
  obtain ⟨ps,hcp,hcols,hin⟩ := countCopy hG.1 (Nat.lt_of_lt_of_le (hp _ hfar) ht.good)
  let L := (ps.flatMap pathEdges).map (f ∘ d)
  have hpath : hasPath (EvenForest.discard (f ∘ d) G L)
      (outside (verts ps.flatten)) (2*a+1) := by
    rcases hstop with hd|⟨x,hx,hx'⟩
    · exact smallDegreeStep h he hG.1 hs hd hin (copyLength hcp) (colorLen hcp _)
    exact blockedStep h he hG.1 ht hs hx hx' hin (copyLength hcp) (colorLen hcp _)
  obtain ⟨P,hP,hl⟩ := hpath
  exact hno (joinCopy hcp hcols hG.1 hP hl)

end
end MixedForest
