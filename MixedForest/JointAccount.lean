import MixedForest.Junction

/-! # Summing the joint loss over actual exterior rows -/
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


theorem supportHits (hp : C.Perm P) (hi : inside A (verts C)) : card A≤hits A P := by
  apply lenSubset (distinctVertices _)
  intro v hv
  have he := vertexMem.mp hv
  exact List.mem_filter.mpr ⟨hp.mem_iff.mp (hi _ he),decide_eq_true he⟩

namespace RimCase
variable (h : RimCase c F q b η G C x f p w μ E)
include h

theorem commonOpening (hj : F.Perm J) (hy : y∉C) (hne : x≠y) :
    ∃ P, C.Perm P ∧ cycleOn G (allV n) P ∧
      JointTest (into G (verts C) x) (into G (verts C) y) J P := by
  have hx := h.peak.2.1
  have hl := h.space.2.2.1
  have h₀ := noStringOf h.mixed h.avoids
  rw [←hl] at h₀
  obtain ⟨H,P,hH,hP,hc⟩ := openTailClosed h.model h.orbit.best.1 hx hy hne
    (by rw [←h.count]; exact h.many) h₀
  have hx' : x∉P := fun h' => hx (hP.perm.mem_iff.mpr h')
  have hy' : y∉P := fun h' => hy (hP.perm.mem_iff.mpr h')
  have hl' : P.length+2=F.sum := by rw [←hP.perm.length_eq,hl]
  have hj' : P.length+2=J.sum := hl'.trans (perm_total hj)
  have ha : ¬Packs H (allV n) J := fun hp => h.avoids ((hp.perm hj.symm).rainbowCopy hH)
  exact ⟨P,hP.perm,hc,
    noAttachment hP.hp hj' hP.join hx' hy' ha (fun _ hi => hP.spokes _ hi.2),
    noAttachment hP.hp hj' (adjSym hP.join) hy' hx' ha (fun _ hi => hP.other _ hi.2),
    hP.scatter h.orbit hx,hP.scatter h.orbit hy,hc.2.1,fun i hi => h.sizes _ (hj.mem_iff.mpr hi),
    hj',fun k hk => blockEnds h.model h.avoids hc hl' hx' hy' hne
      (fun _ hi => hi.2) (fun _ hi => hi.2)
      (J:=[k]) (hj.trans (List.perm_cons_erase hk)) (by simp),
    fun k hk => blockEnds h.model h.avoids hc hl' hy' hx' hne.symm
      (fun _ hi => hi.2) (fun _ hi => hi.2)
      (J:=[k]) (hj.trans (List.perm_cons_erase hk)) (by simp)⟩

theorem rowBound (hy : y∉C) (hne : x≠y) :
    2*p+card (into G (verts C) y)+q+3*(evenCount F+1)≤3*(b+2)+1 := by
  obtain ⟨J,hj,ho⟩ := turnOdds F
  have hq := h.toNoPairCase.params.1
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  rw [h.odds,ha] at ho
  obtain ⟨k,L,rfl,hk,ho⟩ := ho.positive
  obtain ⟨P,hP,_,hT⟩ := h.commonOpening hj hy hne
  have h₁ := hT.weighted hk ho
  have h₂ := supportHits (A:=into G (verts C) x) hP (fun _ hi => hi.1)
  have h₃ := supportHits (A:=into G (verts C) y) hP (fun _ hi => hi.1)
  obtain ⟨h₄,_,h₅⟩ := perm_parameters hj
  rw [←h₄,h.budget,←h₅] at h₁
  rw [←h.count] at h₂
  omega

theorem exceptOne (ha : ∀ y, y∉C → x≠y → card (into G (verts C) y)≤a) :
    E+a≤a*w+p := by
  have hx : outside (verts C) x := h.peak.2.1
  have hh := contacts_step G (W:=verts C) (fun _ hi hm => hi hm) hx
  have hz := contactsMax (G:=G) (A:=without (outside (verts C)) x) (B:=verts C)
    (fun _ hi hm => hi.1 hm) (fun y hy => ha y hy.1 hy.2.symm)
  rw [h.width,←removeOneCard hx,Nat.mul_add,Nat.mul_one,h.total,hh,h.count]
  omega

theorem junctionAccount (ht : p+t=b) (ht' : 3*t+1≤q) :
    2*b*(μ+2) + (q-(3*t+1))*rimWidth q b η ≤
      p*rimWidth q b η + 2*b*(q-(3*t+1)) := by
  have hb := h.toNoPairCase.params.2.1
  let d := q-(3*t+1)
  have he := count_even_pos.mpr h.mixed.2.2
  have ha : d≤p := by unfold d;omega
  have hc := h.exceptOne (a:=p-d) (by
    intro y hy hn;have := h.rowBound hy hn;unfold d;omega)
  have h₀ := h.interpolate (a:=p-d) (d:=d) (k:=1) (by omega) (by omega)
  have h₁ := congrArg (· * rimWidth q b η) (Nat.sub_add_cancel ha)
  change _ + d*_ ≤ _ + 2*b*d
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_one] at h₀
  omega
end RimCase

end
end MixedForest
