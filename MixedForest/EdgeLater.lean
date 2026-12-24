import MixedForest.RoundTight

/-! # Later representatives when a genuine pair is present -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {C : WalkList n}

theorem residualSide (h : IsMixed F) (ht : 3∉F)
    (hq : q=oddCount F) (hd : d+1=matchingBudget F) (ha : 3≤q) :
    2*q≤d ∧ ∃ I J, F.Perm (I++J) ∧ q+1≤I.sum ∧ I.sum≤d ∧
      0<J.sum ∧ J.sum≤2*d+1 := by
  obtain ⟨E,O,hp,_,ho,-,hl,-⟩ := splitParity F
  have hE : 2≤E.sum := by
    obtain ⟨i,hi,hi'⟩ := h.2.2
    have hm := hp.mem_iff.mp hi
    have hiE : i∈E := (List.mem_append.mp hm).resolve_right (fun hh => by have := ho i hh;omega)
    have h₁ := sumAtLeast (F:=E) (d:=2) (by
      intro j hj
      have hJ := hp.mem_iff.mpr (List.mem_append_left _ hj)
      exact h.1 _ hJ)
    have h₂ := List.length_pos_of_mem hiE
    omega
  have hO (i) (hi : i∈O) : 5≤i := by
    have hI := hp.mem_iff.mpr (List.mem_append_right _ hi)
    have := h.1 _ hI;have := ho _ hi
    have : i≠3 := fun hh => ht (hh ▸ hI)
    omega
  have hs := perm_total hp
  rw [List.sum_append] at hs
  have := sum_eq_twice_budget_add_oddCount F
  have := sumAtLeast hO
  have hb : 2*q≤d := by omega
  let t := (q+5)/5
  let Z := O.mergeSort (fun i j => decide (i≤j))
  have hz : Z.Perm O := List.mergeSort_perm _ _
  have hz' : List.Pairwise (·≤·) Z := List.Pairwise.imp (fun e => of_decide_eq_true e)
    (List.pairwise_mergeSort (le:=fun i j : Nat => decide (i≤j))
      (by simp;omega) (by simp;omega) O)
  let I := Z.take t
  let D := Z.drop t
  have heq : I++D=Z := List.take_append_drop _ _
  have hI : I.length=t := by
    have := hz.length_eq
    rw [show I=Z.take t from rfl,List.length_take];unfold t;omega
  have hl' := hz.length_eq
  have hT : (I++D).Perm O := heq.symm ▸ hz
  have hm := hT.length_eq
  rw [List.length_append] at hm
  have h₁ := perm_total hT
  rw [List.sum_append] at h₁
  have h₂ := shortestSum (F:=I) (J:=D) (List.pairwise_append.mp (heq.symm ▸ hz')).2.2
  have h₃ := sumAtLeast (F:=I) (d:=5)
    (fun i hi => hO i (hT.mem_iff.mp (List.mem_append_left _ hi)))
  have h₄ : I.sum≤d := by
    have hx : I.sum*q ≤ O.sum*t := by
      rw [show q=I.length+D.length by omega,Nat.mul_add,←h₁,Nat.add_mul,←hI];omega
    have hy : 5*t≤2*q := by
      unfold t
      by_cases h5 : q≤4
      · have : (q+5)/5=1 := by omega
        omega
      omega
    apply Nat.le_of_mul_le_mul_right (c:=5*q) _ (by omega)
    have hh := Nat.mul_le_mul_left O.sum hy
    have h₀ := Nat.mul_le_mul_right q (show 2*O.sum≤5*d by omega)
    grind
  refine ⟨hb,I,D++E,hp.trans (List.perm_append_comm.trans ?_),by unfold t at *;omega,h₄,?_,?_⟩
  · rw [←List.append_assoc]
    exact hT.symm.append_right _
  · rw [List.sum_append];omega
  rw [List.sum_append];unfold t at *;omega

theorem cycleAndEdge (hr : rep c G)
    (hf : IsMixed F) (h2 : 2∈F) (hn : F.sum≤n)
    (hc : cycleOn G (allV n) C) (hl : C.length=F.sum-2) :
    HasRainbowCopy c F := by
  have hp : F.Perm ([2]++F.erase 2) := List.perm_cons_erase h2
  have hs := perm_total hp;rw [List.sum_append] at hs
  have h₁ : [2].sum=2 := rfl
  have := hf.sizes.2.2.1
  obtain ⟨u,v,hu,hv,he⟩ := twoVerts (A:=outside (verts C)) (by
    have := cardOutside (verts C);rw [cardList hc.2.1] at this;omega)
  obtain ⟨e,he⟩ := pairExists he
  have ha : adj (swapIn c G e) u v := ⟨e,by simp [he],.inl rfl⟩
  obtain ⟨P,hP,hq⟩ := cycleAvoidColor hc hr e
  have h₀ : pathOn (swapIn c G e) (verts C) P :=
    ⟨hP.1,hP.2.1,fun _ h => hq.mem_iff.mpr h,hP.2.2.2⟩
  exact groupPacking (exchange hr e) hp (by omega) (by omega) (fun _ h h' => h h')
    ⟨_,path2 hu hv ha,rfl⟩ ⟨_,h₀,rfl⟩ (by simp) (by rw [←hq.length_eq];omega)

theorem laterWithEdgeGraph (hr : rep c G) (hf : IsMixed F)
    (h2 : 2∈F) (ht : 3∉F) (ha : 3≤oddCount F)
    (hk : antiRamsey (n-1) F + d ≤ UsesColors c)
    (hd : d+1=matchingBudget F) (hhost : 2*d+3*oddCount F+1≤n) :
    HasRainbowCopy c F := by
  obtain ⟨hb,I,J,hp,h₁,h₂,h₃,h₄⟩ := residualSide hf ht rfl hd ha
  have := sum_eq_twice_budget_add_oddCount F
  apply Classical.byContradiction;intro ho
  have hm := soleMinimum hr ho hk
  apply ho
  by_cases hg : connected G (allV n)
  · by_cases hg' : twoConnected G (allV n)
    · have hy : ¬hasPath G (allV n) F.sum := fun hh =>
        ho ((Packs.fromLong hh (by omega) (Nat.le_refl _)).rainbowCopy hr)
      obtain ⟨C,hC,hL⟩ := circumferenceMin hg' (by omega : 1≤d)
        (by rw [cardAll];omega) (fun x _ => by rw [ambientDegree];exact hm x)
      obtain ⟨f,h⟩ := oriented hC
      have hu := connectedCycleRoom hg hC.1 (by omega) (by omega) hy
      by_cases hC₀ : C.length=F.sum-2
      · exact cycleAndEdge hr hf h2 (by omega) hC.1 hC₀
      have hi := h.outsideAtEquality (m:=oddCount F) hg hm hL (by omega : F.sum=_) hb
        (by omega) (by omega) hy
      obtain ⟨A,hA,he⟩ := h.largeIndependent hi hm (by omega) (by omega) (by omega)
      exact exclusiveRows hr hf (by omega) hA (by omega)
    obtain ⟨v,hv⟩ : ∃ v, ¬connected G (without (allV n) v) := by
      apply Classical.byContradiction;intro he
      exact hg' ⟨by rw [cardAll];omega,hg,fun x _ => Classical.byContradiction (fun h => he ⟨x,h⟩)⟩
    exact laterCut hr hp (by omega) h₂ h₃ h₄ (by omega) (by omega) hm hg hv
  exact laterApart hr hp (by omega) h₂ h₃ h₄ (by omega) (by omega) hm hg


def edgeBand (F : List Nat) (n : Nat) : Prop :=
  splitValue (n-1) (matchingBudget F-2) + soleExtra F <
    chooseTwo (F.sum-3)

theorem roomWithEdge (h₆ : 2≤q) (hd : q+2≤d) (hs : 2*d+q+2≤n)
    (h : chooseTwo (2*d+q-1)≤splitValue (n-1) (d-1)+1) :
    2*d+3*q+1≤n := by
  have h₁ := splitExact (by omega : d-1≤n-1)
  rw [show d-1+1=d by omega] at h₁
  have h₂ := twiceChoose d
  have h₃ := twiceChoose (2*d+q-1)
  have he : 2*d+q-1+1=2*d+q := by omega
  apply Nat.le_of_not_gt;intro hn
  have h₄ := Nat.mul_le_mul_left (d-1) (show n-1≤2*d+3*q-1 by omega)
  rw [←h₁] at h₄
  have hv : 2*d+3*q-1+1=2*d+3*q := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hd
  have h₅ : d= d-1+1 := by omega
  have ht : a≤a*a := Nat.le_mul_self _
  rw [ha] at h₂ h₃ h₄
  rw [show 2*(q+2+a)+q-1=3*q+3+2*a by omega] at h₃
  rw [show q+2+a-1=q+1+a by omega,show 2*(q+2+a)+3*q-1=5*q+3+2*a by omega] at h₄
  grind

end
end MixedForest
