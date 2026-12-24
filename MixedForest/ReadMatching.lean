import MixedForest.FrameJoin

/-! # Converting the perfect matching into paths of the required orders -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

theorem cutHeadV (h : (i::P).Nodup) : without (verts (i::P)) i=verts P := by
  have hn := (List.nodup_cons.mp h).1
  funext x;apply propext
  simp only [verts,without,List.mem_cons]
  grind

theorem wirePair (hx : shared G W i j x) : Wired G U (diffV W (without W x)) [i,j] := by
  have hh : diffV W (without W x) x := ⟨hx.1.1,fun h => h.2 rfl⟩
  apply wireOne (i:=i) (j:=j) (x:=x) ⟨⟨hh,hx.1.2⟩,⟨hh,hx.2.2⟩⟩
  intro a b h _
  rcases h.front with ⟨ha,hb⟩|hh
  · exact ⟨ha,(Option.some.inj hb).symm⟩
  obtain ⟨L,R,he⟩ := hh
  have := congrArg List.length he;simp at this;omega

theorem Frames.read (h : Frames F P Q) (ha : apart A S)
    (hv : inside V A) (hp : P.Nodup)
    (hi : inside (verts P) A) (hd : apart V (verts P)) (hz : apart Z A)
    (hu : ∀ i∈P,¬U i)
    (hZ : F.length≤card Z) (hV : card V=2*F.length)
    (hC : C.Nodup) (hc : C.map f=Q)
    (hb : Matched (port G f) (board V (verts C) W W)) :
    Planned G A S U W (frameLabels Z V P) (emptyRows n) F
      (P.length+3*F.length) (2*F.length) := by
  induction h generalizing V Z W C with
  | nil => exact plannedNil
  | @five F P h ih =>
    have hcn : C=[] := by simpa using hc
    subst C
    rw [List.length_cons] at hV hZ
    obtain ⟨z,hz'⟩ := cardPos (S:=Z) (by omega)
    obtain ⟨x,hx⟩ := cardPos (S:=V) (by omega)
    obtain ⟨y,t,hy,ht,hr⟩ := takePairLeft (by rw [cardList hC];rfl) hb hx
    have hs := ih (Z:=without Z z) (V:=without (without V x) y) (fun _ h => hv _ h.1.1) hp hi
      (fun _ hv' => hd _ hv'.1.1) (fun _ h => hz _ h.1) hu
      (by have := removeOneCard hz';omega) (by have := removeOneCard hx;have :=removeOneCard hy;omega)
      hC rfl hr
    exact frameJoin (P:=[]) ha hv hp hi hd hz hz' hx hy (fun _ h => h.1) (wirePair ht) hs
  | @extend L i j F P Q h₁ h₂ h ih =>
    rw [List.length_cons] at hV hZ
    obtain ⟨z,hz'⟩ := cardPos (S:=Z) (by omega)
    cases C with
    | nil => contradiction
    | cons a C =>
      cases C with
      | nil => simp at hc
      | cons b C =>
        simp only [List.map_cons,List.cons.injEq] at hc
        obtain ⟨rfl,rfl,hc⟩ := hc
        obtain ⟨x,r,hx,hr,hm⟩ := takeArm hb (i:=a) (List.mem_cons_self ..)
        rw [cutHeadV hC] at hm
        have hc' := (List.nodup_cons.mp hC).2
        obtain ⟨y,t,hy,ht,hm'⟩ := takeArm hm (i:=b) (List.mem_cons_self ..)
        rw [cutHeadV hc'] at hm'
        have hs := ih (Z:=without Z z) (V:=without (without V x) y) (fun _ h => hv _ h.1.1) (List.nodup_append.mp hp).2.1
          (fun _ h => hi _ (List.mem_append_right _ h))
          (fun _ hv' hp => hd _ hv'.1.1 (List.mem_append_right _ hp))
          (fun _ h => hz _ h.1) (fun _ h => hu _ (List.mem_append_right _ h))
          (by have := removeOneCard hz';omega) (by have := removeOneCard hx;have :=removeOneCard hy;omega)
          (List.nodup_cons.mp hc').2 hc hm'
        apply frameJoin (X:=without (without W r) t) ha hv hp hi hd hz hz' hx hy (fun _ h => h.1.1) _ hs
        have h₃ : diffV W (without (without W r) t) r := ⟨hr.1.1,fun h => h.1.2 rfl⟩
        have h₄ : diffV W (without (without W r) t) t := ⟨ht.1.1.1,fun h => h.2 rfl⟩
        exact wireRest (fun _ h => hu _ (List.mem_append_left _ h))
          ⟨⟨h₃,hr.1.2⟩,⟨h₃,hr.2.2⟩⟩ ⟨⟨h₄,ht.2.2⟩,⟨h₄,ht.1.2⟩⟩
          (fun h => hd x hx (List.mem_append_left _ h)) (Ne.symm ht.1.1.2) h₁ h₂


/-- The entire odd part of the high-count proof. Its index set uses q
fresh indices and precisely the prescribed amount of the hub budget. -/
theorem plannedOddRows (ha : apart A S) (hv : inside U A) (hi : inside V A)
    (hd : apart U V) (hz : apart Z A)
    (ho : ∀ i∈F,5≤i ∧ i%2=1)
    (hq : F.length=q) (hZ : q≤card Z) (hu : card U=2*q)
    (hp : card V+2*q=matchingBudget F)
    (hl : q≤ℓ) (hh : ℓ≤2*q) (hb : card V+q≤ℓ ∨ ℓ=2*q)
    (hr : 2≤q) (hm : 2*q+ℓ≤card S) (hc : 2*r+ℓ≤card S+1)
    (ht : ∀ i,U i → r≤card (into G S i))
    (hf : ∀ j,V j → 2*(card S-card (into G S j)) < card S-ℓ+1)
    (hd' : ∀ j,V j → ∀ i,U i → card (into G S i)≤card (into G S j))
    (h₁ : holes G U S < q*(card S-ℓ+1))
    (h₂ : holes G U S < card S+(2*q-2)*r) :
    Planned G A S U S (unionV Z (unionV U V)) (emptyRows n) F (matchingBudget F+q) (2*q) := by
  obtain ⟨J,Q,hJ,hF⟩ := arrangeFrames F (roster V) ho (by rw [rosterLen,hq,hp])
  have hj : J.length=q := hJ.length_eq.symm.trans hq
  have ⟨_,he,h₃,h₄,h₅⟩ := hF.price
  rw [rosterLen] at h₄
  obtain ⟨T,_,hT⟩ := smallerSet (A:=U) (k:=Q.length) (by omega)
  have hdT := rosterNd T
  obtain ⟨f,hg⟩ := nodupAssign (Q:=Q) hdT hT
  have hV : ∀ i,verts (roster T) i → V (f i) := by
    intro i he
    have h : f i∈Q := hg ▸ (List.mem_map.mpr ⟨i,he,rfl⟩)
    exact inRoster.mp (h₅ _ h)
  have hw : TipRoom G U (verts (roster T)) S f q ℓ r :=
    ⟨fun _ h => ha _ (hv _ h),hu,by rw [cardList hdT,rosterLen,hT];omega,
     by rw [cardList hdT,rosterLen,hT];exact he,hr,hl,hh,hm,hc,ht,fun j h => hf _ (hV _ h),
     fun j h => hd' _ (hV _ h),h₁,h₂⟩
  have hs := hF.read ha hv (rosterNd _) (fun _ h => hi _ (inRoster.mp h))
    (fun _ h he => hd _ h (inRoster.mp he)) hz (fun i h hi => hd _ hi (inRoster.mp h))
    (by omega) (by omega) hdT hg hw.matched
  rw [rosterLen,hj,show card V+3*q=matchingBudget F+q by omega] at hs
  exact (hs.perm hJ.symm).change (fun _ h => h) (by simp [inside,verts,frameLabels,unionV])

end
end MixedForest
