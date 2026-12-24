import MixedForest.ClipTriple

/-! # A pair in the low vertices cannot cost a fresh high color -/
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


theorem externalOld (h : subgraph (EvenForest.discard c G [shade c (u,v)]) R)
    (hu : outside S u) (hv : outside S v) (hne : u≠v) :
    subgraph (externalFresh c G (outside S)) R := by
  rintro e ⟨he,hc⟩
  apply h
  refine ⟨he,?_⟩
  intro hc'
  have := List.mem_singleton.mp hc'
  rw [this] at hc
  exact hc (lowColor c hu hv hne)

theorem twinFresh (hr : rep c G) (h2 : 2∈J) (hN : card S+1=J.sum)
    (hs : 4 ≤ card S) (hd : chooseTwo (card S) + 4 ≤ countIn (externalFresh c G (outside S)) S + card S)
    (hL : 5≤card (outside S)) (hpos : 0<contacts G (outside S) S)
    (hh : ∀ x, ¬S x → ∀ a, S a → adj G x a → 2 ≤ contacts G (without (outside S) x) S) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨x,a,hx,ha,hxa⟩ := contactExists hpos
  have hx' := hh x hx a ha hxa
  obtain ⟨y,b,⟨hy,hyx⟩,hb,hyb⟩ := contactExists (Nat.lt_of_lt_of_le (by decide : 0<2) hx')
  have hy' := hh y hy b hb hyb
  have hap : apart (outside S) S := fun _ h h' => h h'
  by_cases h3 : 0 < contacts G (without (without (outside S) x) y) S
  · obtain ⟨z,p,⟨⟨hz,hzx⟩,hzy⟩,hp,hzp⟩ := contactExists h3
    obtain ⟨u,v,hu,hv,hne,hfx,hfy,hfz⟩ := reserveThree hL x y z
    obtain ⟨R,hR,h₀,hsub⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
    have he : chooseTwo (card S) + 4 ≤ countIn R S + card S := by
      exact Nat.le_trans hd (Nat.add_le_add_right (monoCount (externalOld hsub (show outside S u from hu) hv hne) S) _)
    have h₁ : adj R u v := h₀ (u,v) (by simp)
    by_cases hc : col c x a=shade c (u,v)
    · exact twinSpoke hR h2 hN hs he h₁ hu hv hy hz hb hp hfy hfz hzy.symm
        (adjAfterOne hsub hyb (fun h => crossColors hr.1 hy hx hb ha hyx hyb hxa (h.trans hc.symm)))
        (adjAfterOne hsub hzp (fun h => crossColors hr.1 hz hx hp ha hzx hzp hxa (h.trans hc.symm)))
    by_cases hc' : col c y b=shade c (u,v)
    · exact twinSpoke hR h2 hN hs he h₁ hu hv hx hz ha hp hfx hfz hzx.symm (adjAfterOne hsub hxa hc)
        (adjAfterOne hsub hzp (fun h => crossColors hr.1 hz hy hp hb hzy hzp hyb (h.trans hc'.symm)))
    exact twinSpoke hR h2 hN hs he h₁ hu hv hx hy ha hb hfx hfy hyx.symm (adjAfterOne hsub hxa hc) (adjAfterOne hsub hyb hc')
  have hx₂ := contactOrigin hap hy hx hyx hy' (by
    rwa [show without (without (outside S) y) x = without (without (outside S) x) y by
      funext v;apply propext;unfold without;grind])
  have hy₂ := contactOrigin hap hx hy hyx.symm hx' h3
  obtain ⟨u,v,hu,hv,hne,hfx,hfy,_⟩ := reserveThree hL x y y
  obtain ⟨R,hR,h₀,hsub⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
  obtain ⟨a',ha',hx₁⟩ := contactAfterOne hr.1 hsub hx₂
  obtain ⟨b',hb',hy₁⟩ := contactAfterOne hr.1 hsub hy₂
  have h₁ : adj R u v := h₀ (u,v) (by simp)
  exact twinSpoke hR h2 hN hs (by
    exact Nat.le_trans hd (Nat.add_le_add_right (monoCount (externalOld hsub (show outside S u from hu) hv hne) S) _)) h₁ hu hv hx hy ha' hb' hfx hfy hyx.symm hx₁ hy₁


theorem clippedShort (hr : rep c G) (h2 : 2∈J) (hN : card S+1=J.sum)
    (hs : 9≤card S) (hL : card (outside S)=6)
    (hl : Level c G d) (hS : S=upperRows G d)
    (hD : 6≤d)
    (h₀ : chooseTwo (card S)+4≤countIn (externalFresh c G (outside S)) S+card S)
    (h₁ : chooseTwo (card S)+d+2≤UsesColors c) :
    HasRainbowCopy c (3::J) := by
  have hu := contactsAll G S
  rw [repSize hr] at hu
  have he : outside S=lowerRows G d := by rw [hS]; exact outsideOutside _
  have hh := Nat.le_trans (rainbowBound hr.1 (lowerRows G d)) hl.no.bound
  rw [←he] at hh
  have := countCap G S
  apply Classical.byContradiction;intro hno
  apply hno
  apply twinFresh hr h2 hN (by omega) h₀ (by omega) (by omega)
  intro x hx a ha hxa
  apply Nat.le_of_not_gt;intro hsmall
  have h₀' := upperDegreeSplit G hx
  have hv : deg G x≤d := by rw [hS] at hx;exact Classical.byContradiction hx
  have h₃ := eraseCount G (outside S) x
  have h₄ := contacts_step G (B:=outside S) (W:=S) (fun _ h h' => h h') hx
  have hno' : ¬hasPath G (without (outside S) x) 3 :=
    fun h => hno (lowPathSpoke hr hN (by omega : 4≤card S) (by omega) hx ha hxa h)
  have h₅ := egAvoid (by decide : 1≤3) hno'
  have h₆ := removeOneCard (show outside S x from hx)
  exact hno (clipOutside hr hx (by omega) (by omega) hN h2 (by omega) (by omega)
    (by omega) (by omega))


theorem clippedTrial {φ : Fin m → Fin n} (hφ : ∀ i j,φ i=φ j → i=j)
    (h : Trial (pullColor c φ) J (J.sum+3) (J.sum+2*d)) (h2 : 2∈J)
    (hd : 6≤d) (hk : J.sum+2=2*d) (hm : m=J.sum+5) (hn : m≤n)
    (hh : ∀ u,J.sum≤u → u≤m-1 → antiRamsey u J+m≤UsesColors (pullColor c φ))
    (h₀ : chooseTwo (J.sum-1)+9≤UsesColors (pullColor c φ))
    (h₁ : chooseTwo (J.sum-1)+d+2≤UsesColors (pullColor c φ))
    (h₂ : chooseTwo J.sum+2≤UsesColors c) : HasRainbowCopy c (3::J) := by
  obtain ⟨G,hG⟩ := selectBalanced (pullColor c φ) (d-1)
  have hl := h.admissible hG.full (by omega : 3*d+2≤_) (by omega)
  have he : (3::J).sum=J.sum+3 := by simp;omega
  by_cases hi : J.sum ≤ card (upperRows G d)
  · obtain ⟨_,ha⟩ := h.matching hG.full hl hi hh
    obtain ⟨_,hr⟩ := ha.near hG.toBalanced hl (by omega)
    exact hr.clipped (by rw [←lowerLevelSize G (by omega)];omega) hG.full
      (by simp [h2]) (by omega) (by omega) hd (by omega) hn
      (by rw [he,Nat.add_sub_cancel];exact h₂) hφ
  let S := upperRows G d
  have hf : outside S=lowerRows G d := outsideOutside _
  have ha := hl.spokes.price hG.full.1
  have hb := hl.no.bound
  rw [←hf,outsideOutside,repSize hG.full] at ha
  rw [←hf] at hb
  have hu := cardOutside S
  change ¬J.sum ≤ card S at hi
  have hc := countCap (externalFresh (pullColor c φ) G (outside S)) S
  have hm' : card S+1=J.sum := by
    by_cases hs : card S ≤ J.sum-2
    · have := chooseMonotone hs
      have he := nextChoose (J.sum-2)
      rw [show J.sum-2+1=J.sum-1 by omega] at he
      omega
    omega
  rw [show J.sum-1=card S by omega] at h₀ h₁
  exact (pullCopy hφ (S:=allV n) (fun _ => trivial)
    (clippedShort hG.full h2 hm' (by omega) (by omega) hl rfl hd (by omega) h₁)).forget

end
end MixedForest
