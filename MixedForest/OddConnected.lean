import MixedForest.SixFinish

/-! # The odd path bound for a connected representative -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {s K M r : Nat}

/-- Forcing palette for a single odd path, in the convention that length
in the target list counts vertices. -/
def oddTarget (s n : Nat) : Nat :=
  max (chooseTwo (2*s-1)+2) (splitValue n (s-1)+2)

theorem oddToPair (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ K) : pairTarget s (n+2) ≤ K+(2*s-1) := by
  have h1 := nextChoose (2*s-1)
  rw [show 2*s-1+1=2*s by omega] at h1
  unfold oddTarget at hk
  unfold pairTarget
  rw [splitRowsAdd (by omega)]
  omega

theorem oddIndexAux (hs : 3 ≤ s) (hj : 2 ≤ j)
    (hr : r+j=2*s) (hr' : s+1 ≤ r) (hm : 2*s+1 ≤ M)
    (hk : pairTarget s (M+2) ≤ K) :
    chooseTwo r + j*(M-r) + (2*s-1) < K := by
  have ht := pairSlack (by omega) (by omega) hk
  have h1 := twiceChoose r
  have h2 := twiceChoose (2*s)
  have h3 := congrArg (j*·) (show M-r+r=M by omega)
  have h4 := congrArg (·*r) hr
  have h5 := congrArg (·*j) hr
  have h6 := congrArg (·*s) hr
  have h7 := congrArg (·*s) (show 2*s-1+1=2*s by omega)
  have h8 := Nat.mul_le_mul_left j
    (show 2*M+2 ≤ 5*s+(2*(M-2*s+1)-s) by omega)
  have h9 := Nat.mul_le_mul_right (2*(M-2*s+1)-s) (show j ≤ s-1 by omega)
  have hh := Nat.mul_le_mul_left (s-1-j) (show 4 ≤ 3*j by omega)
  have h10 := congrArg (·*j) (show s-1-j+j+1=s by omega)
  have h11 := congrArg (·*4) (show s-1-j+j+1=s by omega)
  grind

theorem oddIndex (hs : 3 ≤ s) (hj : 2 ≤ j)
    (hr : r+j=2*s) (hr' : s+1 ≤ r) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ K) :
    chooseTwo r + j*(n-r) < K := by
  have := oddIndexAux hs hj hr hr' hn (oddToPair (by omega) hn hk)
  omega

/-- An incident pair and spoke of different colors can be prescribed before
opening the clique-like part. -/
theorem denseTwoStep (hr : rep c G) (hs : 3 ≤ card S)
    (hn : card S+2 ≤ n) (hk : chooseTwo (card S)+2 ≤ UsesColors c)
    (hd : chooseTwo (card S)+5 ≤ countIn G S + card S) :
    HasRainbowCopy c [card S+2] := by
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,_⟩ :=
    incidentChoice (S := S) (c := c) hn (by omega) hk
  have hxy := adjNe (show adj (complete n) x y from ⟨e,he,trivial⟩)
  rw [eqCol c he,eqCol c hf] at hne
  obtain ⟨R,hR,ha,hb,hc⟩ := prescribedPair hr hxy (show y ≠ z by grind) hne
  obtain ⟨Q,hq,hz',hl⟩ := denseStart (G:=R) hz hs (by have := hc S;omega)
  have h1 := pathPrepend (pathWiden hq (T:=allV n) (fun _ _ => trivial)) hz' hb
    trivial (fun h => hy (hq.2.2.1 _ h))
  have h2 := pathPrepend h1 (show (y::Q).head? = some y from rfl) ha trivial
    (by simp [hxy,show x ∉ Q from fun h => hx (hq.2.2.1 _ h)])
  exact repCopy hR (copyPath ⟨_,h2,by simp [hl]⟩)

theorem oddFirst (hr : rep c G) (hs : 3 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ UsesColors c)
    (hS : card S+1=2*s) (hc : UsesColors c ≤ countIn G S + (n-card S)) :
    HasRainbowCopy c [2*s+1] := by
  have h1 := pairSlack (by omega) hn (oddToPair (by omega) hn hk)
  have h2 := Nat.mul_le_mul_right (2*(n-2*s+1)-s) (show 2 ≤ s-1 by omega)
  have h3 := nextChoose (card S)
  rw [hS] at h3
  have h4 := countCap G S
  have he : 2*s-1 = card S := by omega
  unfold oddTarget at hk
  rw [he] at hk
  rw [show 2*s+1 = card S+2 by omega]
  exact denseTwoStep hr (by omega) (by omega) (by omega) (by omega)

theorem oddConnected (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ UsesColors c) (hc : connectedRep c) :
    HasRainbowCopy c [2*s+1] := by
  obtain ⟨G,hr,hc⟩ := hc
  apply Classical.byContradiction
  intro hno
  have hn' : 2*s+1 ≤ card (allV n) := by rw [cardAll];exact hn
  have hf : ¬hasPath G (allV n) (2*s+1) := fun hp => hno (repCopy hr (copyPath hp))
  have hl : splitValue n (s-1)+2 ≤ UsesColors c := Nat.le_trans (Nat.le_max_right _ _) hk
  by_cases h : s=2
  · subst s
    have hu := connectedPathBound hc (by decide) hn' hf
    have ht := splitExact (b:=1) (n:=n) (by omega)
    rw [countAllEdges,cardAll,repSize hr] at hu
    change UsesColors c ≤ max (chooseTwo 3 + 1*(n+1-4)) (chooseTwo 3 + 1*(n+1-4)) at hu
    change splitValue n 1+2 ≤ _ at hl
    rw [show chooseTwo 3=3 by decide] at hu
    rw [show chooseTwo (1+1) = 1 by decide] at ht
    omega
  rcases componentCore hc (by omega) hn' hf with hcore|⟨A,j,hi,hj,hj',ha,hp⟩
  · rw [countAllEdges,cardAll,repSize hr,show (2*s-1)/2=s-1 by omega] at hcore
    omega
  have hu := peelCount hi hp
  rw [countAllEdges,cardAll,repSize hr] at hu
  by_cases he : j = 1
  · subst j
    rw [Nat.one_mul] at hu
    exact hno (oddFirst hr (by omega) hn hk ha hu)
  have := oddIndex (by omega) (by omega) ha (by omega) hn hk
  have := countCap G A
  omega

end
end MixedForest
