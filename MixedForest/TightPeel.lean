import MixedForest.FoldSupport

/-! # Equality after peeling to a fixed order -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {r s : Nat}

theorem peelTo (hi : inside A S) (hp : peels G S A j)
    (ha : card A ≤ r) (hs : r ≤ card S) :
    ∃ B, inside A B ∧ inside B S ∧ card B = r ∧ peels G B A j ∧
      countIn G S ≤ countIn G B + j*(card S-r) := by
  generalize ht : card S = m
  induction m using Nat.strongRecOn generalizing S with
  | ind m ih =>
    by_cases h : card S=r
    · exact ⟨S,hi,fun _ h => h,h,hp,by omega⟩
    obtain ⟨x,hx,hx',hd⟩ := hp S hi (fun _ h => h) (by omega)
    have hw := removeOneCard hx
    have hb : inside A (without S x) := fun z hz => ⟨hi _ hz,fun e => hx' (e ▸ hz)⟩
    have hp' : peels G (without S x) A j :=
      fun U h1 h2 => hp U h1 (fun i h => (h2 i h).1)
    obtain ⟨B,hB,hU,hb',hp'',hc⟩ := ih _ (show card (without S x) < m by omega)
      hb hp' (by omega) rfl
    refine ⟨B,hB,fun i h => (hU i h).1,hb',hp'',?_⟩
    rw [eraseCount G S x,show m-r=card (without S x)-r+1 by omega,Nat.mul_succ]
    omega

theorem minTightPeel (hi : inside A S) (hp : peels G S A j) (hj : j < card A)
    (he : chooseTwo (card A)+j*(card S-card A) ≤ countIn G S) :
    ∀ x, S x → j ≤ degreeIn G S x := by
  intro x hx
  by_cases hx' : A x
  · have ht := peelCount hi hp
    have hc := cliqueOfEdges (G:=G) (A:=A) (by omega)
    have hd := fullDegree (G:=G) hx' (fun y hy he => adjClique hc hx' hy he)
    have := degreeMono (G:=G) (H:=G) hi (fun _ h _ => h) x
    omega
  have hb : inside A (without S x) := fun z hz => ⟨hi _ hz,fun e => hx' (e ▸ hz)⟩
  have hp' : peels G (without S x) A j :=
      fun U h1 h2 => hp U h1 (fun i h => (h2 i h).1)
  have h1 := peelCount hb hp'
  have h2 := cardMono hb
  have h3 := removeOneCard hx
  have h4 := countCap G A
  rw [eraseCount G S x,show card S-card A=card (without S x)-card A+1 by omega,Nat.mul_succ] at he
  omega

/-- In the equality case the two low clique vertices have no neighbor
in the independent set. All its other clique vertices are universal to it. -/
theorem commonHubs (hs : 2 ≤ s) (hS : card S=2*s+1)
    (hmin : ∀ x, S x → s-1 ≤ degreeIn G S x)
    (he : chooseTwo (s+1)+(s-1)*s ≤ countIn G S)
    (hn : ¬hasPath G S (2*s+1)) :
    ∃ A B u v, inside A S ∧ inside B S ∧ card A=s ∧ card B=s-1 ∧
      fullCut G A B ∧ S u ∧ S v ∧ adj G u v ∧
      ¬unionV A B u ∧ ¬unionV A B v ∧ ∀ x, B x → adj G v x := by
  obtain ⟨i,A,U,hi,hi',ha,hA,hd,hU,hu,hd'⟩ :=
    smallSets (G:=G) (S:=S) (by omega) (by rwa [hS])
  obtain ⟨t,ht⟩ := cardPos (S:=A) (by omega)
  have h1 := hmin t (ha _ ht)
  have h2 := hd t ht
  have h3 : i=s := by omega
  rw [h3] at hA hd hu hd'
  let X := diffV S A
  have hX : card X=s+1 := by have := cardSubtract ha;unfold X;omega
  have h4 : chooseTwo (card X)+(s-1)*card A ≤ countIn G S := by rwa [hX,hA]
  obtain ⟨h0,hc,hfull⟩ := priceAtEquality ha hd h4
  have hu' := cardAfter U A
  obtain ⟨u,v,hux,hvx,hne⟩ := twoVerts (A:=diffV U A) (by omega)
  have hz (z : Fin n) (hz : diffV U A z) : X z := ⟨hU z hz.1,hz.2⟩
  have hlow (z : Fin n) (hz' : diffV U A z) (x : Fin n) (hx : A x) : ¬adj G x z := by
    intro had
    have hv := hz z hz'
    have h5 := fullDegree (G:=G) hv (fun y hy he => adjClique hc hv hy he)
    have h6 := degreeDiff G ha hv.1 hv.2
    have h7 := hd' z hz'.1
    have h8 : 0 < card (into G A z) :=
      List.length_pos_of_mem (vertexMem.mpr (show into G A z x from ⟨hx,adjSym had⟩))
    change degreeIn G S z=degreeIn G X z + _ at h6
    omega
  let B := without (without X u) v
  have hbu := removeOneCard (hz u hux)
  have hbv := removeOneCard (X:=without X u) (x:=v) ⟨hz v hvx,hne.symm⟩
  have hB : card B=s-1 := by unfold B;omega
  have hb : inside B X := fun _ h => h.1.1
  refine ⟨A,B,u,v,ha,fun z h => (hb z h).1,hA,hB,?_,(hz u hux).1,(hz v hvx).1,
    adjClique hc (hz _ hux) (hz _ hvx) hne,?_,?_,?_⟩
  · intro x y hx hy
    have ht : inside (neighbors (induced G S) x) B := by
      intro z h
      obtain ⟨h',_,hz'⟩ := indAdj.mp h
      have hu0 : z ≠ u := by rintro rfl;exact hlow _ hux _ hx h'
      have hv0 : z ≠ v := by rintro rfl;exact hlow _ hvx _ hx h'
      exact ⟨⟨⟨hz',fun hz => noEdges h0 hx hz h'⟩,hu0⟩,hv0⟩
    have heq := eqOfCard ht (by change card B ≤ degreeIn G S x;rw [hB,hfull x hx];exact Nat.le_refl _)
    exact (indAdj.mp (show adj (induced G S) x y by change neighbors _ _ y;rw [heq];exact hy)).1
  · exact fun h => h.elim hux.2 (fun t => t.1.2 rfl)
  · exact fun h => h.elim hvx.2 (fun t => t.2 rfl)
  exact fun x h => adjClique hc (hz _ hvx) (hb x h) h.2.symm


theorem tightPack (ha : 1 ≤ i) (hd : 1 ≤ j)
    (hS : card S=2*(i+j)+1)
    (hmin : ∀ x, S x → i+j-1 ≤ degreeIn G S x)
    (he : chooseTwo (i+j+1)+(i+j-1)*(i+j) ≤ countIn G S)
    (hn : ¬hasPath G S (2*(i+j)+1)) :
    Packs G S [2*i+1,2*j] := by
  obtain ⟨A,B,u,v,hA,hB,ha',hb',hf,hu,hv,huv,hu',hv',hvx⟩ :=
    commonHubs (by omega) hS hmin he hn
  obtain ⟨X,hX,hx⟩ := smallerSet (A:=A) (k:=i+1) (by omega)
  obtain ⟨Y,hY,hy⟩ := smallerSet (A:=B) (k:=i) (by omega)
  obtain ⟨a,ha⟩ := cardPos (S:=X) (by omega)
  obtain ⟨P,hp,_,hl⟩ := startFull G ha (hf.symm.small hY hX) (by omega) (by omega)
  have hi : inside (unionV X Y) S := onUnion
    (fun x h => hA x (hX x h)) (fun x h => hB x (hY x h))
  have hup : u ∉ P := fun h => hu' ((hp.2.2.1 _ h).imp (hX _) (hY _))
  have hvp : v ∉ P := fun h => hv' ((hp.2.2.1 _ h).imp (hX _) (hY _))
  have hp' := pathWiden hp hi
  by_cases hj : j=1
  · exact packsTogether hp' (path2 hu hv huv)
      (by simp [apart,verts];grind) (by omega) (by simp [hj])
  let T := diffV B Y
  let U := diffV A X
  have ht : card T=j-1 := by unfold T; have := cardSubtract hY;omega
  have ht' : card U=j-1 := by unfold U;have := cardSubtract hX;omega
  obtain ⟨b,hb⟩ := cardPos (S:=T) (by omega)
  have hc : fullCut G U T := hf.small (diff_in A X) (diff_in B Y)
  obtain ⟨Q,hq,hq',hlen⟩ := startFull G hb hc (by omega) (by omega)
  have hq'' := pathWiden hq (onUnion (S:=S)
    (fun x h => hB x h.1) (fun x h => hA x h.1))
  have hqx : ∀ z ∈ Q, unionV A B z := by
    intro z hz
    exact (hq.2.2.1 _ hz).elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
  have hR := pathPrepend hq'' hq' (hvx b hb.1) hv (fun h => hv' (hqx _ h))
  have hd' := adjNe huv
  have hT := pathPrepend hR rfl huv hu (by simp [hd',show u ∉ Q from fun h => hu' (hqx _ h)])
  refine packsTogether hp' hT ?_ (by omega) (by simp only [List.length_cons];omega)
  intro z hz hz'
  rcases List.mem_cons.mp hz' with rfl|h
  · exact hup hz
  rcases List.mem_cons.mp h with rfl|h
  · exact hvp hz
  rcases hp.2.2.1 _ hz with hx|hy <;> rcases hq.2.2.1 _ h with hl|hr
  · exact hf.apart _ (hX _ hx) hl.1
  · exact hr.2 hx
  · exact hl.2 hy
  exact hf.apart _ hr.1 (hY _ hy)

/-- A tight disintegration lets us keep precisely the final 2s+1
vertices without losing equality in their edge count. -/
theorem peelPack (ha : 1 ≤ i) (hd : 1 ≤ j) (hij : s=i+j)
    (hi : inside A S) (hp : peels G S A (s-1))
    (hA : card A=s+1) (hS : 2*s+1 ≤ card S)
    (he : chooseTwo (s+1)+(s-1)*(card S-(s+1)) ≤ countIn G S)
    (hn : ¬hasPath G S (2*s+1)) :
    Packs G S [2*i+1,2*j] := by
  obtain ⟨B,hB,hB',hb,hp',hu⟩ := peelTo hi hp (by omega : card A ≤ 2*s+1) hS
  have hh : chooseTwo (s+1)+(s-1)*s ≤ countIn G B := by
    rw [show card S-(s+1)=s+(card S-(2*s+1)) by omega,Nat.mul_add] at he
    omega
  have hd' := minTightPeel hB hp' (by omega)
    (by rw [hA,hb,show 2*s+1-(s+1)=s by omega];exact hh)
  subst s
  refine (tightPack ha hd hb hd' hh ?_).mono hB'
  rintro ⟨P,hp,hP⟩
  exact hn ⟨P,pathWiden hp hB',hP⟩

end
end MixedForest
