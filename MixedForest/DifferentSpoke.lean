import MixedForest.TwinSpoke

/-! # Disjoint attachments in two colors -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


/-- Comparing two origins against the same outside edge avoids any
assumption on the positions of representative colors. -/
theorem differentSpoke (hr : rep c G) (hs : 0<card S) (hW : card S+4 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c) :
    ∃ u v x a, ¬S u ∧ ¬S v ∧ ¬S x ∧ S a ∧ u ≠ v ∧ free u v x ∧ col c u v ≠ col c x a := by
  apply Classical.byContradiction;intro hn
  have hh (u v x a) (hu : ¬S u) (hv : ¬S v) (hx : ¬S x)
      (ha : S a) (he : u≠v) (hf : free u v x) : col c u v = col c x a :=
    Classical.byContradiction fun h => hn ⟨u,v,x,a,hu,hv,hx,ha,he,hf,h⟩
  obtain ⟨a,ha⟩ := cardPos hs
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  have hg (z b : Fin n) (hz : ¬S z) (hb : S b) : col c z b = col c x a := by
    have hg : ∃ t, ¬S t ∧ t≠x ∧ (z=x ∨ t=z) := by
      by_cases ht : z=x
      · exact ⟨y,hy,hxy.symm,.inl ht⟩
      exact ⟨z,hz,ht,.inr rfl⟩
    obtain ⟨t,ht,he,hm⟩ := hg
    have hr : inside S (free t x) := by intro v hv;unfold free;unfold outside at hx;grind
    have hw := free_card he
    have hz' := cardSubtract hr
    obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,hne⟩ := twoVerts (A:=diffV (free t x) S) (by omega)
    exact (hh u v z b hu' hv' hz hb hne (by unfold free at *;grind)).symm.trans
      (hh u v x a hu' hv' hx ha hne ⟨hu.2.symm,hv.2.symm⟩)
  have hall (u v) (hu : ¬S u) (huv : u≠v) : col c u v = col c x a := by
    by_cases hv : S v
    · exact hg u v hu hv
    have hi : inside S (free u v) := by intro v hv';unfold free;grind
    obtain ⟨z,hz,hz'⟩ := cardPos (S:=diffV (free u v) S)
      (by have := cardSubtract hi;have := free_card huv;omega)
    exact (hh _ _ _ _ hu hv hz' ha huv hz).trans (hg _ _ hz' ha)
  have hp := offCore (S:=S) hr [col c x a] (by
    intro e he
    have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
    rw [edgeCol c e,List.mem_singleton]
    by_cases h : S e.val.1
    · rw [colSym]
      exact hall _ _ (fun ht => he ⟨h,ht⟩) hne.symm
    exact hall _ _ h hne)
  rw [List.length_singleton] at hp
  have := countCap (EvenForest.discard c G [col c x a]) S
  omega

theorem oneShortReserve {d : Nat} (hr : rep c G) (h2 : 2 ∈ F)
    (hu : card S+3=F.sum) (hn : card S+4 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c)
    (hs : 3≤card S) (hl : card S+2≤2*d) (hd : 5≤d)
    (hm : ∀ x, S x → d≤degreeIn G S x) : HasRainbowCopy c F := by
  obtain ⟨u,v,x,a,hu',hv,hx,ha,he,hf,hc⟩ := differentSpoke hr (by omega) hn hk
  obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v),(x,a)])
    (by simp [he];grind) (by simp [shade,hc])
  have hi : inside S (free u v) := by intro v hv';unfold free;grind
  have hcy := degreeBlocked (L:=[(u,v),(x,a)].map (shade c)) hr.1 hs hm (by simp) hd (by omega)
    (by simp;omega) (by simp;omega)
  obtain ⟨P,hP,hh,hℓ⟩ := pathOrder hcy ha (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hB) hi) hh (hA (x,a) (by simp)) hf
    (fun h => hx (hP.2.2.1 _ h))
  exact pathAndPair hR (hA (u,v) (by simp)) h2 ⟨_,hp,rfl⟩ (by simp;omega)


/-- After one ban, any obstructing degree index has to charge its
ordinary vertices as well as the two possible endpoints of the ban. -/
theorem NearRegular.trace {d : Nat} (h : NearRegular G d S T B) (hr : rep c G)
    (hd : 6≤d) (hs : 3≤card S) (hl : card S ≤ 2*d) (ht : card T≤3) (i : Nat) :
    hasPath (EvenForest.discard c G [i]) S (card S) := by
  apply Classical.byContradiction;intro hn
  obtain ⟨j,A,_,hj,hj',ha,he,hdeg,_⟩ := smallSets hs hn
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  have h₁ := h.floor _ (ha x hx)
  have h₂ := hdeg _ hx
  have h₃ := degreeBanIn hr.1 x S [i]
  rw [List.length_singleton] at h₃
  have hi : inside (diffV A T) S := fun _ h => ha _ h.1
  have hG := minCharge hi (k:=d) (fun x hx => h.regular x (hi x hx) hx.2)
  have hR := lowCharge hi (k:=j-1) (fun x hx => hdeg x hx.1)
  have hmono := monoCount (H:=G) (G:=EvenForest.discard c G [i]) (fun _ h => h.1) (diffV S (diffV A T))
  have hS := discardLoss hr.1 S [i]
  have hB := discardLoss hr.1 (diffV A T) [i]
  rw [List.length_singleton] at hS hB
  have hh : (d-(j-1))*card (diffV A T) ≤ 2 := by rw [Nat.sub_mul];omega
  have := cardAfter A T
  have := Nat.mul_le_mul_left (d-(j-1)) (show 1≤card (diffV A T) by omega)
  have := Nat.mul_le_mul_left (d-(j-1)) (show 2≤card (diffV A T) by omega)
  have := Nat.mul_le_mul_left (d-(j-1)) (show 3≤card (diffV A T) by omega)
  omega

theorem NearRegular.edgeFinish {d : Nat} (h : NearRegular G d S T B)
    (hh : F.sum-3+card T ≤ card S) (hr : rep c G) (h2 : 2∈F)
    (hu : 2*d≤F.sum) (hu' : F.sum≤2*d+1) (hd : 6≤d) (hn : F.sum<n)
    (hk : chooseTwo (F.sum-3)+2 ≤ UsesColors c) :
    HasRainbowCopy c F := by
  by_cases he : 2*d+1 ≤ card S
  · obtain ⟨R,hR,hp⟩ : ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
      obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
      obtain ⟨A,hA,hx'⟩ := componentAt G hx
      by_cases hr' : 2*d+1 ≤ card A
      · refine ⟨G,hr,longComponentOdd (T:=B) hA.2.1 hr' ?_ ?_⟩
        · intro v hv _
          rw [componentDegree hA hv]
          have := h.floor _ (hA.1 _ hv);have := h.small;omega
        intro v hv ha
        rw [componentDegree hA hv]
        exact ⟨h.mild _ (hA.1 _ hv) ha,h.total _ (hA.1 _ hv)⟩
      obtain ⟨y,hy,hny⟩ := cardPos (S:=diffV S A) (by have := cardSubtract hA.1;omega)
      obtain ⟨C,hC,hy'⟩ := componentAt G hy
      exact h.join (by omega) hr hA hC (EvenForest.CycleBound.separate hA hC hy' hny)
    exact (Packs.fromLong hp (by omega) hu').rainbowCopy hR
  by_cases hshort : card S=F.sum-3
  · apply oneShortReserve (d:=d) hr h2 (by omega : card S+3=F.sum) (by omega)
      (by rwa [hshort]) (by omega) (by omega) (by omega)
    exact fun x hx => h.regular x hx (fun h => by have := removeOneCard h;omega)
  have hl : card T≤3 := by omega
  by_cases hF : F.sum ≤ card S
  · obtain ⟨P,hp,he⟩ := h.trace hr hd (by omega) (by omega) hl 0
    have h' : pathOn G S P := pathLift hp (fun _ h => h.1)
    exact (Packs.fromLong ⟨P,h',he⟩ (by omega) hF).rainbowCopy hr
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
  have hi : inside S (free u v) := by intro v hv';unfold free;unfold outside at hu hv;grind
  obtain ⟨P,hp,he⟩ := h.trace hr hd (by omega) (by omega) hl (shade c (u,v))
  exact pathAndPair hR (hA (u,v) (by simp)) h2
    (pathLengthDown (pathWiden (pathLift hp hB) hi) (k:=F.sum-2) (by omega) (by omega)) (by omega)

end
end MixedForest
