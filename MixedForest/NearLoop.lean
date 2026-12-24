import MixedForest.PrivateArms

/-! # At most one internal color is lost at the two-step extension -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem privateLoop {L : List Nat} (hs : 3 ≤ card S)
    (hd : ∀ x, S x → d ≤ degreeIn G S x) (h2 : 4 ≤ d)
    (hbase : card S ≤ 2*d)
    (loss : ∀ A, inside A S → countIn G A ≤ countIn (EvenForest.discard c G L) A+1) :
    hasCycle (EvenForest.discard c G L) S (card S) := by
  apply Classical.byContradiction; intro hn
  obtain ⟨i,A,hc,hi,ha,hA,hl⟩ := cycleObstruction hs hn
  have hG := minCharge hA (k:=d) (fun x hx => hd x (hA x hx))
  have hR := lowCharge hA hl
  have he := monoCount (H:=G) (G:=EvenForest.discard c G L) (fun _ h => h.1) (diffV S A)
  have hS := loss S (fun _ h => h)
  have hB := loss A hA
  have hh : (d-i)*card A ≤ 2 := by rw [Nat.sub_mul];omega
  have hsmall := Nat.mul_le_mul_left (d-i) hi
  have hp := Nat.mul_le_mul_left (d-i) (show 1≤card A from ha)
  have := Nat.mul_le_mul_right i (show 1≤d-i by omega)
  have := Nat.mul_le_mul_left (d-i) (show 2≤i by omega)
  omega

theorem twoOnCore {i j : Nat} (hr : rainbow c G)
    (h : i ∉ colors c (induced (complete n) S) ∨ j ∉ colors c (induced (complete n) S)) :
    ∀ A, inside A S → countIn G A ≤ countIn (EvenForest.discard c G [i,j]) A+1 := by
  intro A ha
  have hn {e : Edge n} (he : endsIn A e) : c e ∈ colors c (induced (complete n) S) :=
    (memColors _).mpr ⟨e,⟨trivial,ha _ he.1,ha _ he.2⟩,rfl⟩
  rcases h with h|h
  · have h' : induced (EvenForest.discard c G [i,j]) A = induced (EvenForest.discard c G [j]) A := by
      funext e;apply propext
      have hx : endsIn A e → c e ≠ i := fun he hh => h (hh ▸ hn he)
      simp [induced,EvenForest.discard];grind
    unfold countIn;rw [h'];exact discardLoss hr A [j]
  have h' : induced (EvenForest.discard c G [i,j]) A = induced (EvenForest.discard c G [i]) A := by
    funext e;apply propext
    have hx : endsIn A e → c e ≠ j := fun he hh => h (hh ▸ hn he)
    simp [induced,EvenForest.discard];grind
  unfold countIn;rw [h'];exact discardLoss hr A [i]

theorem oneBanExtension (hr : rep c G) (hs : 3 ≤ card S) (h0 : card S < n)
    (hm : ∀ x, S x → d ≤ degreeIn G S x) (hd : 4 ≤ d)
    (hu : card S ≤ 2*d) :
    ∃ R, rep c R ∧ hasPath R (allV n) (card S+1) := by
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨y,hy⟩ := cardPos (S:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(y,x)]) (by simp;grind [outside]) (by simp)
  have hv := privateLoop (L:=[(y,x)].map (shade c)) hs hm hd hu fun A _ => discardLoss hr.1 A _
  obtain ⟨P,hP,heq,hl⟩ := pathOrder hv hx (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hsub) (T:=allV n) (fun _ _ => trivial))
    heq (ha (y,x) (by simp)) trivial (fun h => hy (hP.2.2.1 _ h))
  exact ⟨_,hR,_,hp,by simp [hl]⟩

theorem privateTwoStep (hr : rep c G) (hs : 3 ≤ card S) (h0 : card S+2 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c)
    (hm : ∀ x, S x → d ≤ degreeIn G S x) (hd : 4 ≤ d)
    (hu : card S < 2*d) :
    ∃ R, rep c R ∧ hasPath R (allV n) (card S+2) := by
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,hOut⟩ :=
    incidentChoice (S:=S) (c:=c) h0 (by omega) hk
  have hxy := adjNe (show adj (complete n) x y from ⟨e,he,trivial⟩)
  rw [eqCol c he,eqCol c hf] at hne hOut
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y),(y,z)])
    (by simp [hxy];grind) (by simp [shade,hne])
  have hv := privateLoop (L:=[(x,y),(y,z)].map (shade c)) hs hm hd (by omega)
    (show ∀ A, inside A S → countIn G A ≤ countIn (EvenForest.discard c G [col c x y,col c y z]) A+1 from twoOnCore hr.1 hOut)
  obtain ⟨P,hP,heq,hl⟩ := pathOrder hv hz (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hsub) (T:=allV n) (fun _ _ => trivial))
    heq (ha (y,z) (by simp)) trivial (fun h => hy (hP.2.2.1 _ h))
  have hp' := pathPrepend hp (show (y::P).head?=some y from rfl) (ha (x,y) (by simp)) trivial
    (by simp [hxy,show x∉P from fun h => hx (hP.2.2.1 _ h)])
  exact ⟨_,hR,_,hp',by simp [hl]⟩



theorem NearRegular.finish {B : VSet n} (h : NearRegular G d S T B)
    (hh : 2*d-1+card T ≤ card S) (hd : 4 ≤ d) (hr : rep c G) (hn : 2*d+1≤n)
    (hk : chooseTwo (2*d-1)+2 ≤ UsesColors c) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
  by_cases hl : card S < 2*d+1
  · by_cases hex : ∀ x, S x → d ≤ degreeIn G S x
    · by_cases hs : card S=2*d
      · rw [←hs]
        exact oneBanExtension hr (by omega) (by omega) hex hd (by omega)
      have hs' : card S = 2*d-1 := by omega
      rw [show 2*d+1 = card S+2 by omega]
      exact privateTwoStep hr (by omega) (by omega) (by rwa [hs']) hex hd (by omega)
    obtain ⟨x,hx,hdeg⟩ : ∃ x, S x ∧ degreeIn G S x < d :=
      Classical.byContradiction fun hn => hex fun x hx => Nat.le_of_not_gt fun ha => hn ⟨x,hx,ha⟩
    have ht : T x := Classical.byContradiction fun ha => Nat.not_le_of_gt hdeg (h.regular x hx ha)
    have := removeOneCard ht
    obtain ⟨P,hP,hhd,hln⟩ := oneRooted (S:=S) (d:=d) (by omega) (by omega)
      hx (by have := h.floor _ hx;omega)
      (fun y hy hn => h.regular _ hy (fun h' => hn (equalSingle h' ht (by omega))))
    obtain ⟨y,hy,ha⟩ := externalNeighbor (G:=G) hx (by have := h.total _ hx;omega)
    have hp := pathPrepend (pathWiden hP (T:=allV n) (fun _ _ => trivial))
      hhd (adjSym ha) trivial (fun h => hy (hP.2.2.1 _ h))
    exact ⟨G,hr,_,hp,by simp;omega⟩
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨A,hA,hx'⟩ := componentAt G hx
  by_cases hu : 2*d+1 ≤ card A
  · refine ⟨G,hr,longComponentOdd (T:=B) hA.2.1 hu ?_ ?_⟩
    · intro v hv _
      rw [componentDegree hA hv]
      have := h.floor _ (hA.1 _ hv);have := h.small;omega
    intro v hv ha
    rw [componentDegree hA hv]
    exact ⟨h.mild _ (hA.1 _ hv) ha,h.total _ (hA.1 _ hv)⟩
  obtain ⟨y,hy,hny⟩ := cardPos (S:=diffV S A) (by have := cardSubtract hA.1;omega)
  obtain ⟨C,hC,hy'⟩ := componentAt G hy
  exact h.join hd hr hA hC (EvenForest.CycleBound.separate hA hC hy' hny)


/-- In odd order, a monotone predecessor price removes the degree-window restriction. -/
theorem Trial.matchingContradiction (h : Trial c J N D) (hd : 4 ≤ d)
    (ho : N=2*d+1)
    (hm : ∀ u, J.sum ≤ u → u ≤ n-1 → antiRamsey u J ≤ antiRamsey (n-1) J)
    (hp : 3*d+1 ≤ D) (hb : N+2*d≤D+4)
    (hs : D+3<N+2*d → n≤N+3)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c)
    (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N) : False := by
  obtain ⟨G,hG⟩ := selectBalanced c (d-1)
  have hl : Level c G d := by
    by_cases h' : N+2*d≤D+3
    · exact h.admissible hG.full (by omega) h'
    have ha := h.oddSpokes hG.toBalanced hd ho hb (hs (by omega))
    exact ⟨h.trianglesAt hG.full hp (by have := hs (by omega);omega) ha,ha⟩
  have hu := h.highSize hG.full (by omega) hk hn hl
  have h0 := h.order
  obtain ⟨_,he⟩ := h.matching hG.full hl (by omega) (fun _ hu h' => Nat.le_trans (Nat.add_le_add_right (hm _ hu h') _) h.center)
  have h1 : N-2=2*d-1 := by omega
  rw [h1] at hu hk
  obtain ⟨_,hr⟩ := he.near hG.toBalanced hl (by omega)
  obtain ⟨R,hR,hℓ⟩ := hr.finish (by rw [←lowerLevelSize G (by omega)];omega) hd hG.full (by have := h.host;omega) hk
  exact h.noPath hR (by rwa [ho])

end
end MixedForest
