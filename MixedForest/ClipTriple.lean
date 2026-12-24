import MixedForest.ReturnCore

/-! # A rainbow triple and a surviving spoke after clipping -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}

variable {μ E : Nat}

variable {I L Z : VSet n} {d₁ d₂ N₁ : Nat}

variable {ℓ : Nat}


theorem trialTradeEnd (hr : rep c R) (hx : ¬S x)
    (hd : chooseTwo (card S)+4≤countIn R S+card S)
    (hs : 4≤card S) (hn : card S+1=J.sum)
    (hc : 2≤card (into R S x))
    {γ : Nat} (hH : rep c H) (ht : Packs H (outside (plusRoot S x)) [3])
    (he : subgraph (induced (EvenForest.discard c R [γ]) (plusRoot S x)) H) :
    HasRainbowCopy c (3::J) := by
  have hi : inside S (plusRoot S x) := fun _ h => Or.inr h
  have hh : chooseTwo (card S)+3≤countIn H S+card S := by
    have hh := discardLoss hr.1 S [γ]
    have h₁ : countIn (EvenForest.discard c R [γ]) S ≤ countIn H S :=
      monoSize (fun e hh => ⟨he e ⟨hh.1,hi _ hh.2.1,hi _ hh.2.2⟩,hh.2⟩)
    simp only [List.length_singleton] at hh;omega
  have hh' := contactAfterOne hr.1 (R:=EvenForest.discard c R [γ]) (i:=γ) (fun _ h => h) hc
  obtain ⟨a,ha,hv⟩ := hh'
  have hv' : adj H x a := by
    obtain ⟨e,he',he''⟩ := (indAdj.mpr
      (show adj (EvenForest.discard c R [γ]) x a ∧ plusRoot S x x ∧ plusRoot S x a
        from ⟨hv,.inl rfl,hi _ ha⟩))
    exact ⟨e,he',he _ he''⟩
  obtain ⟨P,hP,ha',hl⟩ := denseStart ha (by omega) hh
  have hp := pathPrepend (pathWiden hP hi) ha' hv' (.inl rfl) (fun h => hx (hP.2.2.1 _ h))
  have ht' := ht.append (Packs.cut (F:=J) hp (by simp;omega)) (fun _ h h' => h h')
  exact ht'.rainbowCopy hH

theorem accessBannedPair (hr : rep c R) (hx : ¬S x)
    (hd : chooseTwo (card S)+5≤countIn R S+card S)
    (hs : 4≤card S) (hn : card S+1=J.sum) (h₂ : 2∈J)
    (hc : 2≤card (into R S x))
    (hu : without (outside S) x u) (hv : without (outside S) x v)
    (hh : adj R u v)
    (hy : without (outside S) x y) (ha : S i) (hy' : adj R y i) (huy : u≠y)
    (hz : without (outside S) x z) (hzu : z≠u) (hzv : z≠v) (hzy : z≠y) :
    HasRainbowCopy c (3::J) := by
  by_cases h : col c y i=col c u z
  · have he : col c u v≠col c u z := by
      obtain ⟨e,he,hR⟩ := hy'
      have ht : endsIn (plusRoot S y) e := by
        rcases pairVertices he with h|h <;> unfold endsIn plusRoot <;> grind
      have h₀ := offReserved hr hh (S:=plusRoot S y) (by unfold plusRoot;exact not_or.mpr ⟨huy,hu.1⟩) hR ht
      rw [eqCol c he,h] at h₀;exact Ne.symm h₀
    have hlow (a) (ha : without (outside S) x a) : ¬plusRoot S x a :=
      fun hh => hh.elim ha.2 ha.1
    obtain ⟨H,hH,ht,he'⟩ := tradeTriple hr hh (hlow u hu) (hlow v hv) (hlow z hz) ⟨hzu,hzv⟩ he
    exact trialTradeEnd hr hx (by omega) hs hn hc hH ht he'
  obtain ⟨H,hH,h₀,hsub⟩ := prescribe hr (L:=[(u,z)]) (by simp [Ne.symm hzu]) (by simp)
  obtain ⟨a,ha',hx'⟩ := contactAfterOne hr.1 hsub hc
  have he := monoCount hsub S
  have he' := discardLoss hr.1 S [shade c (u,z)]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil] at he he'
  exact twinSpoke hH h₂ hn hs (by omega) (h₀ (u,z) (by simp)) hu.1 hz.1 hx hy.1 ha' ha
    ⟨hu.2.symm,hz.2.symm⟩ ⟨huy.symm,hzy.symm⟩ hy.2.symm hx' (adjAfterOne hsub hy' h)


theorem clipOutside (hr : rep c R) (hx : ¬S x)
    (hd : chooseTwo (card S)+5≤countIn R S+card S)
    (hs : 4≤card S) (hn : card S+1=J.sum) (h₂ : 2∈J)
    (hc : 2≤card (into R S x))
    (hl : 6≤card (outside S))
    (he : 1≤countIn R (without (outside S) x))
    (ht : 2≤countIn R (without (outside S) x)+contacts R (without (outside S) x) S) :
    HasRainbowCopy c (3::J) := by
  let L := without (outside S) x
  have hL : 5≤card L := by
    have := removeOneCard (show outside S x from hx);unfold L;omega
  obtain ⟨u,v,hu,hv,hᵣ⟩ := someInside he
  by_cases hm : 0<contacts R L S
  · obtain ⟨y,i,hy,hi,hy'⟩ := contactExists hm
    obtain ⟨z,⟨hz,hz'⟩,hzu,hzv,hzy⟩ : ∃ z,L z ∧ z≠u ∧ z≠v ∧ z≠y := by
      obtain ⟨z,t,hz,_,_,h₁,h₂,h₃⟩ := reserveThree (S:=outside L) (by rwa [outsideOutside]) u v y
      exact ⟨z,Classical.byContradiction hz,h₁.1.symm,h₂.1.symm,h₃.1.symm⟩
    by_cases hh : u=y
    · subst u;exact accessBannedPair hr hx hd hs hn h₂ hc hv hu (adjSym hᵣ) hy hi hy'
        (adjNe hᵣ).symm ⟨hz,hz'⟩ hzv hzu hzy
    exact accessBannedPair hr hx hd hs hn h₂ hc hu hv hᵣ hy hi hy' hh ⟨hz,hz'⟩ hzu hzv hzy
  have hm' : 2≤countIn R L := by unfold L at *;omega
  by_cases hp : hasPath R L 3
  · obtain ⟨i,hi⟩ := cardPos (S:=into R S x) (by omega)
    exact lowPathSpoke hr hn hs (by omega) hx hi.1 hi.2 hp
  have hmm : OneNeighbor R L := by
    intro i j k hi hj hk he hf
    exact Classical.byContradiction fun hn => hp ⟨_,path3 hj hi hk (adjSym he) hf hn,rfl⟩
  have hh := matchedEdgeCount hmm hu hv hᵣ
  obtain ⟨a,b,ha,hb,hf⟩ := someInside
    (show 0<countIn R (without (without L u) v) by omega)
  have hhi : inside (plusRoot S x) (free u v) := by
    intro i hi; constructor
    · intro h;subst i;exact hi.elim hu.2 hu.1
    intro h;subst i;exact hi.elim hv.2 hv.1
  obtain ⟨_,_,hH,hp,he⟩ := traded hr hᵣ hf hhi ⟨ha.1.2,ha.2⟩ ⟨hb.1.2,hb.2⟩
    (fun h => h.elim ha.1.1.2 ha.1.1.1) (fun h => h.elim hb.1.1.2 hb.1.1.1)
  exact trialTradeEnd hr hx (by omega) hs hn hc hH hp he

end
end MixedForest
