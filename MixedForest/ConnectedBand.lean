import MixedForest.PairCenters

/-! # Connectivity at the first two sizes of the high set -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {N d D : Nat}

theorem strongCycle {L : List Nat} (hr : rainbow c G) (hs : 3 ≤ card S)
    (hd : ∀ x, S x → d ≤ degreeIn G S x) (h1 : L.length ≤ 2) (h2 : 7 ≤ d)
    (hbase : card S ≤ 2*d) : hasCycle (EvenForest.discard c G L) S (card S) := by
  apply Classical.byContradiction; intro hn
  obtain ⟨i,A,hc,hi,ha,hA,hl⟩ := cycleObstruction hs hn
  have hG := minCharge hA (k:=d) (fun x hx => hd x (hA x hx))
  have hR := lowCharge hA hl
  have he := monoCount (H:=G) (G:=EvenForest.discard c G L) (fun _ h => h.1) (diffV S A)
  have hS := discardLoss hr S L
  have hB := discardLoss hr A L
  have hh : (d-i)*card A ≤ 2*L.length := by rw [Nat.sub_mul];omega
  obtain ⟨x,hx⟩ := cardPos ha
  have := degreeBanIn hr x S L
  have := hd x (hA _ hx)
  have := hl x hx
  have := Nat.le_mul_of_pos_left (card A) (by omega : 0<d-i)
  omega

theorem oneShortStrong {d : Nat} (hr : rep c G) (h2 : 2 ∈ F)
    (hu : card S+3=F.sum) (hn : card S+4 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c)
    (hs : 3≤card S) (hl : card S≤2*d) (hd : 7≤d)
    (hm : ∀ x, S x → d≤degreeIn G S x) : HasRainbowCopy c F := by
  obtain ⟨u,v,x,a,hu',hv,hx,ha,he,hf,hc⟩ := differentSpoke hr (by omega) hn hk
  obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v),(x,a)])
    (by simp [he];grind) (by simp [shade,hc])
  have hi : inside S (free u v) := by intro v hv';unfold free;grind
  have hcy := strongCycle (L:=[(u,v),(x,a)].map (shade c)) hr.1 hs hm (by simp) hd (by omega)
  obtain ⟨P,hP,hh,hℓ⟩ := pathOrder hcy ha (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hB) hi) hh (hA (x,a) (by simp)) hf
    (fun h => hx (hP.2.2.1 _ h))
  exact pathAndPair hR (hA (u,v) (by simp)) h2 ⟨_,hp,rfl⟩ (by simp;omega)



theorem connectedDensity (hr : rainbow c G) (hd : 7≤d)
    (hmin : ∀ u, U u → d≤degreeIn G U u+3)
    (hk : 2*d ≤ k+1) (hu : k≤card U) (hu' : card U≤k+1)
    (he : chooseTwo k ≤ countIn G U + k + 7) (i : Nat) :
    connected (EvenForest.discard c G [i]) U := by
  let H := EvenForest.discard c G [i]
  apply Classical.byContradiction;intro hn
  obtain ⟨A,hA,hp⟩ := componentProper _ (by omega) hn
  have part (A : VSet n) (ha : component H U A) : 5≤card A := by
    obtain ⟨x,hx⟩ := ha.2.1.1
    have hm := usualBound (G:=H) hx
    rw [componentDegree ha hx] at hm
    have h₀ := degreeBanIn hr x U [i]
    rw [List.length_singleton] at h₀
    change degreeIn G U x ≤ degreeIn H U x + 1 at h₀
    have := hmin x (ha.1 _ hx)
    by_cases hs : 5≤card A
    · exact hs
    have he : ∀ v,A v → degreeIn H U v ≤ d-4 := by
      intro v hv;have hh := usualBound (G:=H) hv;rw [componentDegree ha hv] at hh;omega
    have hq := lossOneSet (i:=i) hr ha.1 (d:=d-3) (l:=d-4) (fun y hy => by
      have := hmin y (ha.1 _ hy);omega) he
    rw [show d-3-(d-4)=1 by omega,Nat.one_mul] at hq;omega
  have h₁ := part A hA
  obtain ⟨y,hy,hn⟩ := cardPos hp
  obtain ⟨C,hC,hy'⟩ := componentAt H hy
  have hsep := EvenForest.CycleBound.separate hA hC hy' hn
  have h₂ := cardMono (show inside C (diffV U A) from fun v hv => ⟨hC.1 _ hv,fun h => hsep _ h hv⟩)
  have h₃ := part C hC
  obtain ⟨hs,hc⟩ := componentSplit (G:=H) hA
  have hh := discardLoss hr U [i]
  rw [List.length_singleton] at hh
  change countIn G U ≤ countIn H U+1 at hh
  have hq : chooseTwo (card U) = chooseTwo (card A) + chooseTwo (card (diffV U A)) +
      card A * card (diffV U A) := by
    have h₄ := twiceChoose (card U)
    have h₅ := twiceChoose (card A)
    have h₆ := twiceChoose (card (diffV U A))
    grind
  have hcap1 := countCap H A
  have hcap2 := countCap H (diffV U A)
  have hmul := Nat.zero_le ((card A-5)*(card (diffV U A)-5))
  have heq : (card A-5)*(card (diffV U A)-5)+5*card U=card A*card (diffV U A)+25 := by
    have h₇ : card A-5+5=card A := by omega
    have h₈ : card (diffV U A)-5+5=card (diffV U A) := by omega
    grind
  have hmax := chooseMonotone hu'
  rw [nextChoose] at hmax;omega



theorem threeLevels (hr : rep c G) (hl : Level c G d) (hd : 7≤d) (hn : 0<n) (hn' : n≤2*d+10) :
    card (levelSet G d)≤3 := by
  apply Nat.le_of_not_gt;intro hh
  change 3<atLevel G d at hh
  have he := chargeTwo (d:=d-1) hr (by rwa [show d-1+1=d by omega]) hn (by omega)
    (by rw [show d-1+1=d by omega];omega)
  rw [show d-1+1=d by omega] at he
  have := Nat.mul_le_mul_left (d-1) (show 4≤atLevel G d by omega)
  omega

theorem NearRegular.added (h : NearRegular G d S T B) (hr : rainbow c G)
    (hd : 7≤d) (ht : card T≤3) (hu : U=diffV S T)
    (hc : connected (EvenForest.discard c G [i]) U) :
    connected (EvenForest.discard c G [i]) S := by
  subst U
  apply connectedExtendSet hc (diff_in S T)
  intro v hv _
  apply Classical.byContradiction;intro hno
  have hlow := h.floor _ hv
  have he := degreeBanIn hr v S [i]
  rw [List.length_singleton] at he
  have hh : degreeIn (EvenForest.discard c G [i]) S v ≤ card T := by
    apply cardMono;intro u hu
    obtain ⟨ha,_,hs⟩ := indAdj.mp hu
    exact Classical.byContradiction fun h => hno ⟨u,⟨hs,h⟩,ha⟩
  omega

theorem narrowCore (h : NearRegular G d S T B) (hr : rep c G)
    (hd : 7≤d) (ht : card T≤3) (hu : U=diffV S T)
    (hs : card U + card T=card S) (hm : ∀ x, U x → d≤degreeIn G U x + card T)
    (hk : 2*d ≤ k+1) (hk' : k≤2*d)
    (hU : k≤card U) (hU' : card U≤k+1)
    (hn : k+6≤n) (he : chooseTwo k ≤ countIn G U + k + 7)
    (h2 : 2∈F) (hF : k+3=F.sum) (hp : chooseTwo k+2≤UsesColors c) :
    HasRainbowCopy c F := by
  have hl : Border G d S B := ⟨h.small,h.total,h.mild,h.floor⟩
  by_cases hshort : card S=k
  · have hz : card T=0 := by omega
    exact oneShortStrong (d:=d) hr h2 (by omega : card S+3=F.sum) (by omega)
      (by rwa [hshort]) (by omega) (by omega) hd
      (fun x hx => h.regular _ hx (fun h => by have := removeOneCard h;omega))
  obtain ⟨u,v,hu',hv,hne⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
  have hi : inside S (free u v) := by intro v hv';unfold free;unfold outside at hu' hv;grind
  have hc := connectedDensity hr.1 hd (fun x hx => by have := hm x hx;omega)
    hk hU hU' he (shade c (u,v))
  have hc' := h.added hr.1 hd ht hu hc
  obtain ⟨P,hp,hl⟩ := hl.insidePath hd hr.1 ht h.regular hc' (k:=F.sum-2)
    (by omega) (by omega) (by omega)
  exact pathAndPair hR (hA (u,v) (by simp)) h2 ⟨P,pathWiden (pathLift hp hB) hi,hl⟩ (by omega)

theorem Trial.reducedContradiction (h : Trial c J N D) (h2 : 2∈J) (_hn : N<n)
    (hd : 8 ≤ d) (hu : 2*d≤N) (hu' : N≤2*d+1)
    (hm : ∀ u, J.sum ≤ u → u ≤ n-1 → antiRamsey u J + n ≤ UsesColors c)
    (hp : 3*(d-1)+2 ≤ D) (hb : N+2*(d-1)≤D+3)
    (hp₁ : ∀ u, J.sum ≤ u → u+4 ≤ n → antiRamsey u J+n+d ≤ UsesColors c+3)
    (hp₂ : ∀ u, J.sum ≤ u → u+5 ≤ n → antiRamsey u J+n+2*d ≤ UsesColors c+4)
    (hn₁ : J.sum+6≤n) (hn₂ : n≤J.sum+10)
    (hk : chooseTwo J.sum+2 ≤ UsesColors c)
    (hw : chooseTwo J.sum+n+6 ≤ UsesColors c+2*J.sum) : False := by
  obtain ⟨G,hG⟩ := selectBalanced c (d-2)
  have hl := h.admissible hG.full hp hb
  have h₀ := h.order
  have hm' : (3::J).sum=N := by simp;omega
  apply h.avoid
  by_cases hi : J.sum ≤ card (upperRows G (d-1))
  · by_cases hs : J.sum+2≤card (upperRows G (d-1))
    · obtain ⟨B,hb⟩ := h.border hG.toBalanced (by omega) hl rfl hs hp₁ hp₂
      exact hb.finish hd hG.full (by simp [h2]) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨_,he⟩ := h.matching hG.full hl hi hm
    obtain ⟨B,hr⟩ := he.near hG.toBalanced hl (by omega)
    have hc := hl.spokes.edgeBound hG.full.1 hl.no (by omega)
    rw [repSize hG.full] at hc
    change UsesColors c ≤ countIn G (upperRows G (d-1))+(n-1) at hc
    apply narrowCore (k:=J.sum) hr hG.full (by omega)
      (threeLevels hG.full hl (by omega) (by omega) (by omega))
      (U:=upperRows G (d-1)) _ (lowerLevelSize G (by omega)) (fun _ hx => hG.toBalanced.levelInternal hl hx)
      (by omega) (by omega) hi (by omega) hn₁ (by omega) (by simp [h2]) (by omega) hk
    funext x;apply propext;unfold upperRows outside lowerRows diffV levelSet;omega
  let S := upperRows G (d-1)
  have hc := hl.spokes.edgeBound hG.full.1 hl.no (by omega)
  rw [repSize hG.full] at hc
  change UsesColors c ≤ countIn G S+(n-1) at hc
  change ¬J.sum ≤ card S at hi
  have hc' := countCap G S
  have hL := cardOutside S
  have hk' := nextChoose (J.sum-1)
  have hk'' := nextChoose (J.sum-2)
  rw [show J.sum-1+1=J.sum by omega] at hk'
  rw [show J.sum-2+1=J.sum-1 by omega] at hk''
  have he : card S=J.sum-1 := by
    by_cases hm : card S ≤ J.sum-2
    · have := chooseMonotone hm;omega
    omega
  rw [he] at hc'
  have hf : outside S=lowerRows G (d-1) := outsideOutside _
  have hno := Nat.le_trans (rainbowBound hG.full.1 (lowerRows G (d-1))) hl.no.bound
  rw [←hf] at hno
  have hg := contactsAll G S
  rw [repSize hG.full] at hg
  apply smallHighSpokes (S:=S) (d:=d-1) hG.full h2 (by omega) (by omega) (by rw [he];omega)
    (by omega) (by omega) _ (by rw [he];omega)
  intro x hx
  exact Classical.byContradiction hx



end
end MixedForest
