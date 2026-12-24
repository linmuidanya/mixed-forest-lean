import MixedForest.SingleGap

/-! # Disjoint second-neighbor sets and the exceptional exterior edge -/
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


theorem FourGap.noEdge (h : FourGap G C P x f g A I B T U b)
    (hi : i∉C) (hj : j∉C) (he : adj G i j)
    (hb : 4≤b) (hl : 2*b≤card (into G (verts C) i)+card (into G (verts C) j)+2)
    (hi' : card (into G (verts C) i)≤b)
    (hj' : card (into G (verts C) j)≤b) : False := by
  have hc := h.order
  have ha (a z) (hp : a∉C) (hq : z∉C) (h' : adj G a z)
      (hd : 2≤card (into G (verts C) z))
      (hh : card (into G (verts C) a)≤b) : card (into G (verts C) a)<b := by
    by_cases hu : card (into G (verts C) a)=b
    · have ht := (h.main.pairedMaximum hp hq h' rfl rfl (by omega) (by omega)).2 hd
      omega
    omega
  have := ha _ _ hi hj he (by omega) hi'
  have := ha _ _ hj hi (adjSym he) (by omega) hj'
  let Y := into G (verts C) i
  let Z := into G (verts C) j
  have hY : inside Y T := h.allLabels hi rfl (by unfold Y;omega)
  have hZ : inside Z T := h.allLabels hj rfl (by unfold Z;omega)
  have hr := (h.main.rootSpacing (by omega) hi hj he rfl rfl).2.1
  have hh : apart (forward (jump f 2) Y) Z := by
    rintro _ ⟨i,hy,rfl⟩;exact hr _ hy
  have hx : inside (unionV (forward (jump f 2) Y) Z) T := by
    rintro _ (⟨i,hy,rfl⟩|hz)
    · exact h.toLabel _ (h.toRim i (hY i hy))
    · exact hZ _ hz
  have hv := cardMono hx
  rw [sizeDisjoint hh,h.main.jumpCard (fun _ hh => hh.1),h.sizes.2.2.2.2.2.1] at hv
  unfold Y Z at hv;omega

namespace ThirdCase
variable (d₄ : FourGap G C P x f g A I B T U b)
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h d₄

theorem detached : countIn G (outside (verts C))=0 := by
  apply noCross.insideZero
  intro i j hi hj he
  let X := outside (verts C)
  have ht := h.tightLoss (X:=X) rfl
  have hi' : active G (verts C) i := h.allActive.symm ▸ hi
  have hj' : active G (verts C) j := h.allActive.symm ▸ hj
  have h₀ := h.lostCross (X:=X) rfl
  have h₁ := h.leastCost
  have he' := h.pairedSum hi' hj' he
  have ha : apart X (verts C) := fun _ hh => hh
  have hj₀ : without X i j := ⟨hj,(adjNe he).symm⟩
  have hu : apart (without X i) (verts C) := fun _ hh => hh.1
  have hv : apart (without (without X i) j) (verts C) := fun _ hh => hh.1.1
  have h₂ := contactsMax (G:=G) (k:=b) hv (fun _ hh => h.cap hh.1.1)
  have h₃ : w=card X := h.width
  rw [contacts_step G ha hi,contacts_step G hu hj₀,h₃,←removeOneCard (show X i from hi),
    ←removeOneCard hj₀,Nat.mul_succ,Nat.mul_succ] at h₀
  have := h.toNoPairCase.params
  exact d₄.noEdge hi hj he (by omega) (by omega) (h.cap hi) (h.cap hj)

theorem allCross (hy : y∉C) : b+η≤card (into G (verts C) y)+1 := by
  have := h.detached d₄
  have := h.offCount hy
  omega

theorem rimHoles (hb : 3≤b) :
    missing G T+holes G T (outside T)+η+1≤card (outside T) := by
  have ht := h.tightLoss rfl
  have hx := h.detached d₄
  have hs := h.space
  have hh := h.toNoPairCase.params
  have hu := d₄.sizes.2.1
  have hv := d₄.sizes.2.2.2.2.2.1
  have hr := contacts_subset (G:=G) (show apart (outside (verts C)) (verts C) from fun _ h => h)
    (A:=T) (by
      intro y i hy hi he
      have := h.allCross d₄ hy
      exact d₄.allLabels hy rfl (by omega) _ ⟨hi,he⟩) hu
  have h₀ := holesTotal G (show apart (outside (verts C)) T from fun _ h ht => h (hu _ ht))
  rw [←hr,←h.width,hv,Nat.mul_succ,Nat.mul_comm w] at h₀
  have h₁ := (d₄.charge.net d₄.gap (T:=T) (by rw [d₄.labels,d₄.rim])).2.2.2
  rw [←h.loss] at h₁
  have h₂ : chooseTwo (b+1)=chooseTwo b+b := by
    have := twiceChoose b;have := twiceChoose (b+1);grind
  have := cardOutside T
  rw [holesOut G hu]
  omega
end ThirdCase


theorem cutOneLabel (G : Graph n) (hi : T i) :
    holes G (without T i) (outside (without T i))+card (outside T)≤
      missing G T+holes G T (outside T)+card (into G (outside T) i) := by
  have hs : inside (without T i) T := fun _ hi => hi.1
  have hh := innerHoles G hs
  have hh' := holesStep G (show apart T (outside T) from fun _ h h' => h' h) hi
  rw [holesOut G hs,holesFlip G (outside T)]
  omega

theorem NoPairCase.oddFirst (h : NoPairCase c F 1 b η) :
    ∃ k m, 2≤k ∧ 1≤m ∧ b+1=k+m ∧ contained F [2*k+1,2*m+2] := by
  obtain ⟨e,he,he'⟩ := h.mixed.2.2
  obtain ⟨o,hu,ho'⟩ := h.mixed.2.1
  have hp := List.perm_cons_erase he
  have hj := perm_total hp
  rw [List.sum_cons] at hj
  have hm : o∈F.erase e := (List.mem_cons.mp (hp.mem_iff.mp hu)).resolve_left (by omega)
  have hl := perm_total (List.perm_cons_erase hm)
  rw [List.sum_cons] at hl
  have := h.sizes e he;have := h.sizes o hu;have := h.params
  refine ⟨(F.erase e).sum/2,e/2-1,by omega,by omega,by omega,?_⟩
  rw [show 2*((F.erase e).sum/2)+1=(F.erase e).sum by omega,show 2*(e/2-1)+2=e by omega]
  have ht : F.Perm (F.erase e ++ [e]) := hp.trans (List.perm_append_singleton _ _).symm
  simpa using cutGroups [F.erase e,[e]] (F:=F) (by simpa using ht)

namespace ThirdCase
variable (d₄ : FourGap G C P x f g A I B T U b)
variable (h : ThirdCase c F 1 b η 𝒯 G C x f b w μ)
include h d₄

theorem largerGap (hb : 3≤b) : False := by
  have hs := h.space
  have hp := h.toNoPairCase.params
  have hw := (h.tightLoss rfl).1
  have hh := h.rimHoles d₄ hb
  have hu := d₄.sizes.2.1
  have hv := d₄.sizes.2.2.2.2.2.1
  have hf (i) (hi : T i) : 3≤card (into G (outside T) i) := by
    apply Classical.byContradiction;intro he
    have hd := cutOneLabel G hi
    have := removeOneCard hi
    exact h.toNoPairCase.thin (A:=without T i) h.repr.2.1 (by omega) (by omega)
      (by omega) (by omega)
  let V : VSet n := fun i => I i ∧ B i
  have hV : inside V U := by rw [d₄.rim];exact fun _ hi => .inl hi.1
  have hs' : card V+1=b := by
    have := sizeIntersect I B
    rw [←d₄.rim,d₄.charge.left,d₄.charge.right,d₄.sizes.2.2.2.2.1] at this
    unfold V;omega
  have h₀ := cardOutside T
  let Z := unionV V (outside (verts C))
  have hz : inside Z (outside T) := fun i hi => hi.elim
    (fun h => d₄.sizes.2.2.2.1 _ (hV _ h)) (fun h' h => h' (hu i h))
  have ht : card (outside T)≤card Z+2 := by
    unfold Z
    rw [sizeDisjoint (show apart V (outside (verts C)) from fun _ hi he =>
      he (d₄.charge.inI _ hi.1)),←h.width]
    omega
  have hd (i) (hi : Z i) : card (into G T i)<card T := by
    rw [hv]
    apply Nat.lt_succ_of_le
    have h₁ : inside (into G T i) (into G (verts C) i) := fun _ hh => ⟨hu _ hh.1,hh.2⟩
    exact Nat.le_trans (cardMono h₁) (hi.elim (fun h' => d₄.charge.regular i h'.1 h'.2) (h.cap))
  obtain ⟨k,m,hk,hm,hl,hf'⟩ := h.toNoPairCase.oddFirst
  have hg := denseEvenPrefix h.repr.2.1 (show apart T (outside T) from fun _ h h' => h' h)
    (by omega) (by omega) (by omega) hz ht hd hf hk hm (by omega) (by omega)
  exact h.avoids (rainbowContain hf' hg)
end ThirdCase

end
end MixedForest
