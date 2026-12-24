import MixedForest.BridgePaths

/-! # The path closure and both Chvátal index sets -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {P : WalkList n} {A B : VSet n}

def unCone (H : Graph (n+1)) : Graph n := fun e => H (coneEdge e)

theorem coneMembership {e : Edge n} (h : e ∈ edgeBetween x y) :
    coneEdge e ∈ edgeBetween x.castSucc y.castSucc := by
  rcases pairVertices h with h|h
  · obtain ⟨rfl,rfl⟩ := h
    simp [edgeBetween,coneEdge,e.property]
  obtain ⟨rfl,rfl⟩ := h
  have hh : ¬ e.val.2.val < e.val.1.val :=
    Nat.not_lt_of_ge (Nat.le_of_lt e.property)
  simp [edgeBetween,coneEdge,e.property,hh]

theorem unConeAdj {H : Graph (n+1)} :
    adj (unCone H) x y ↔ adj H x.castSucc y.castSucc := by
  constructor
  · rintro ⟨e,h,he⟩
    exact ⟨_,coneMembership h,he⟩
  intro ha
  obtain ⟨e,he⟩ := getEdge (show x ≠ y by intro h; subst y;exact adjNe ha rfl)
  exact ⟨e,he,edgeOfAdj ha _ (coneMembership he)⟩

theorem coneBack {K : Graph (n+1)} (h : subgraph (cone G) K) :
    subgraph (cone (unCone K)) K := by
  intro e he
  rcases he with ht | ⟨a,b,ha,hb,hab⟩
  · exact h e (.inl ht)
  have hh := unConeAdj.mp hab
  rw [←ha,←hb] at hh
  exact edgeOfAdj hh e (by simp [onEdges,edgeBetween,e.property])

theorem pathCone {K : Graph (n+1)} (h : subgraph (cone G) K)
    (hp : pathOn (unCone K) S P) (hl : 2 ≤ P.length) :
    cycleOn K (coneSet S) (Fin.last n :: P.map Fin.castSucc) := by
  have hP : pathOn K (coneSet S) (P.map Fin.castSucc) := by
    refine ⟨by simpa using hp.1,mappedDistinct hp.2.1
      (fun _ _ _ _ he => Fin.castSucc_inj.mp he),?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact coneSetCast.mpr (hp.2.2.1 _ hi)
    · intro e he
      unfold pathGraph onEdges at he
      rw [coneEdgePath] at he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hp.2.2.2 _ hi
  have hh := List.head?_eq_some_head hp.1
  have ht := List.getLast?_eq_some_getLast hp.1
  let u := P.head hp.1
  let v := P.getLast hp.1
  have h1 : (P.map Fin.castSucc).head? = some u.castSucc := by rw [List.head?_map,hh];rfl
  have h2 : (Fin.last n :: P.map Fin.castSucc).getLast? = some v.castSucc := by
    rw [List.getLast?_cons_of_ne_nil hP.1,List.getLast?_map,ht];rfl
  have h3 := pathPrepend hP h1 (adjSym (coneApex h (coneNotLast _))) (.inl rfl) (by simp [coneNotLast])
  exact kpClose h3 rfl h2 (coneApex h (coneNotLast _)) (by simp; omega)

structure ClosedPath (G : Graph n) (S : VSet n) : Prop where
  noPath : ¬hasPath G S (card S)
  lowSum : ∀ x y, S x → S y → x ≠ y → ¬adj G x y →
    degreeIn G S x + degreeIn G S y + 2 ≤ card S

theorem pathClosure (hm : 2 ≤ card S) (hn : ¬hasPath G S (card S)) :
    ∃ H, subgraph G H ∧ ClosedPath H S := by
  have hc : circBelow (cone G) (coneSet S) (card (coneSet S)) := by
    have hn' : ¬hasPath G S (card S - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    rw [coneSetCard,show card S + 1 = card S - 1 + 2 by omega]
    exact coneSetCirc hn'
  obtain ⟨K,hg,hc,hk⟩ := closureDegree (by rw [coneSetCard];omega) hc
  refine ⟨unCone K,fun _ h => hg _ ((coneOldEdge _).mpr h),⟨?_,?_⟩⟩
  · rintro ⟨P,hp,hl⟩
    have ht := hc _ (pathCone hg hp (by omega))
    rw [List.length_cons,List.length_map,coneSetCard] at ht
    omega
  intro x y hx hy hn ha
  have hd := hk _ _ (coneSetCast.mpr hx) (coneSetCast.mpr hy)
    (fun h => hn (Fin.castSucc_inj.mp h)) (fun h => ha (unConeAdj.mpr h))
  rw [coneSetCard] at hd
  have h1 := coneDegree (coneBack hg) hx
  have h2 := coneDegree (coneBack hg) hy
  omega


theorem smallerSet (ha : k ≤ card A) : ∃ B, inside B A ∧ card B = k := by
  refine ⟨verts ((vertices A).take k),fun v hv => vertexMem.mp (List.mem_of_mem_take hv),?_⟩
  rw [cardList ((distinctVertices A).take)]
  exact List.length_take_of_le ha

theorem ClosedPath.indices (hc : ClosedPath G S) (hm : 3 ≤ card S) :
    ∃ i A B, 1 ≤ i ∧ 2*i ≤ card S ∧
      inside A S ∧ card A = i ∧ (∀ x, A x → degreeIn G S x ≤ i-1) ∧
      inside B S ∧ card B = card S-i+1 ∧ (∀ x, B x → degreeIn G S x ≤ card S-i-1) := by
  have hshort : circBelow G S (card S) := by
    intro P hp
    exact Nat.lt_of_not_ge fun h => hc.noPath (pathLengthDown (dcOpen hp).1 (by omega) h)
  obtain ⟨x,y,hx,hy,hxy,hn,hd,hmax⟩ := maxMissing hm hshort
  have hlo := hc.lowSum _ _ hx hy hxy hn
  let i := degreeIn G S y+1
  let U := diffV (without S x) (neighbors (induced G S) x)
  let B := diffV S (neighbors (induced G S) y)
  have hU : degreeIn G S x + card U = card (without S x) :=
    cardSubtract (fun _ h => ⟨(indAdj.mp h).2.2,(adjNe h).symm⟩)
  have hB : degreeIn G S y + card B = card S :=
    cardSubtract (fun _ h => (indAdj.mp h).2.2)
  have ht := removeOneCard hx
  obtain ⟨A,ha,hA⟩ := smallerSet (A:=U) (k:=i) (by unfold i;omega)
  refine ⟨i,A,B,by unfold i;omega,by unfold i;omega,fun _ h => (ha _ h).1.1,hA,?_,
    fun _ h => h.1,by unfold i;omega,?_⟩
  · intro v hv
    have hu := ha _ hv
    have h := hmax x v hx hu.1.1 hu.1.2.symm (fun h => hu.2 (indAdj.mpr ⟨h,hx,hu.1.1⟩))
    unfold i;omega
  intro v hv
  by_cases he : v = y
  · subst v; unfold i; omega
  have h := hmax y v hy hv.1 (Ne.symm he) (fun h => hv.2 (indAdj.mpr ⟨h,hy,hv.1⟩))
  unfold i;omega

theorem smallSets (hm : 3 ≤ card S) (hn : ¬hasPath G S (card S)) :
    ∃ i A B, 1 ≤ i ∧ 2*i ≤ card S ∧
      inside A S ∧ card A = i ∧ (∀ x, A x → degreeIn G S x ≤ i-1) ∧
      inside B S ∧ card B = card S-i+1 ∧ (∀ x, B x → degreeIn G S x ≤ card S-i-1) := by
  obtain ⟨H,hsub,hcl⟩ := pathClosure (by omega) hn
  obtain ⟨i,A,B,hi,hh,ha,hA,h1,hb,hB,h2⟩ := hcl.indices hm
  have hl (v : Fin n) : degreeIn G S v ≤ degreeIn H S v :=
    degreeMono (fun _ h => h) (fun _ h _ => hsub _ h) v
  exact ⟨i,A,B,hi,hh,ha,hA,fun x hx => Nat.le_trans (hl x) (h1 x hx),
    hb,hB,fun x hx => Nat.le_trans (hl x) (h2 x hx)⟩


theorem countRestrict (G : Graph n) (ha : inside A S) :
    countIn (induced G S) A = countIn G A := by
  have he : induced (induced G S) A = induced G A := by
    funext e
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ha _ h.2.1,ha _ h.2.2⟩,h.2⟩⟩
  unfold countIn; rw [he]

theorem countComplement (G : Graph n) (S A : VSet n) :
    countIn (induced G S) (outside A) = countIn G (diffV S A) := by
  have he : induced (induced G S) (outside A) = induced G (diffV S A) := by
    funext e; apply propext
    unfold induced endsIn diffV outside
    grind
  unfold countIn;rw [he]

theorem lowStep (G : Graph n) (ha : inside A S) (hx : A x) :
    countIn G A + countIn G (diffV S (without A x)) =
      countIn G (without A x) + countIn G (diffV S A) + degreeIn G S x := by
  have h := countStep (R:=induced G S) hx
  rwa [countRestrict G ha,countRestrict G (A:=without A x) (fun _ h => ha _ h.1),
    countComplement,countComplement] at h

theorem lowCharge {A : VSet n} (ha : inside A S) (hd : ∀ x, A x → degreeIn G S x ≤ k) :
    countIn G S + countIn G A ≤ countIn G (diffV S A) + k*card A := by
  by_cases hh : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hh
    have hc := removeOneCard hx
    have hpre := lowCharge (A:=without A x)
      (fun _ h => ha _ h.1) (fun _ h => hd _ h.1)
    have ht := lowStep G ha hx
    have he := hd x hx
    rw [←hc,Nat.mul_succ]
    omega
  have he : diffV S A = S := by
    funext x
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun hx =>
      hh (List.length_pos_of_mem (vertexMem.mpr hx))⟩⟩
  rw [emptyCount G (Nat.eq_zero_of_not_pos hh),he]
  omega
termination_by card A
decreasing_by omega

theorem tightLow (ha : inside A S) (hd : ∀ x, A x → degreeIn G S x ≤ k)
    (he : countIn G (diffV S A) + k*card A ≤ countIn G S + countIn G A)
    (hx : A x) : degreeIn G S x = k := by
  have hc := removeOneCard hx
  have hpre := lowCharge (G:=G) (S:=S) (A:=without A x) (k:=k)
    (fun _ h => ha _ h.1) (fun _ h => hd _ h.1)
  have ht := lowStep G ha hx
  have hh := hd x hx
  rw [←hc,Nat.mul_succ] at he
  omega

end
end MixedForest
