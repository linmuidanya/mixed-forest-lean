import MixedForest.EdgeBlock

/-! # Two independent palette inequalities on the residual cycle window -/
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


structure EdgeCycle (c : Coloring n) (F : List Nat) (q b η w : Nat)
    (R : Graph n) (u v : Fin n) (C : WalkList n) (f : Fin n → Fin n)
    (x : Fin n) (s d p μ E : Nat) : Prop extends EdgeResidual c F q b η w R u v where
  orbit : Orbit R (free u v) C f
  peak : Peak R (free u v) C x
  len : C.length=2*b+s
  rangeS : 1≤s ∧ s≤q
  gap : s+d=q+1
  count : p=card (into R (verts C) x)
  loss : μ=missing R (verts C)
  exterior : E=countIn R (diffV (free u v) (verts C))+
    contacts R (diffV (free u v) (verts C)) (verts C)

theorem EdgeResidual.rim (h : EdgeResidual c F q b η w R u v) :
    ∃ C f x s d p μ E, EdgeCycle c F q b η w R u v C f x s d p μ E := by
  obtain ⟨P,hp,h₀,h₁⟩ := h.window
  have := h.params
  obtain ⟨C,x,hc,hx,_⟩ := getPeak hp (by omega)
  have := hp.2 _ hc.1
  have := hc.2 _ hp.1
  obtain ⟨f,hf⟩ := oriented hc
  exact ⟨C,f,x,C.length-2*b,2*b+q+1-C.length,_,_,_,h,hf,hx,by omega,
    by omega,by omega,rfl,rfl,rfl⟩

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem insideC : inside (verts C) (free u v) :=
  fun _ hi => h.orbit.best.1.2.2.1 _ hi

theorem dimensions : 2≤b ∧ 1≤s ∧ 1≤d ∧ s+d=q+1 ∧ C.length=2*b+s ∧
    card (verts C)=2*b+s ∧ card (diffV (free u v) (verts C))=w+d := by
  have := h.toEdgeResidual.params
  have := h.len;have := h.gap;have := h.rangeS
  have := cardList h.orbit.best.1.2.1
  have := cardSubtract h.insideC
  omega

theorem prices : μ+b*(w+d)+reserveMargin q η≤E+chooseTwo (b+s) ∧
    2*μ+2+d*(2*(2*b+s)+d-1)≤2*E+4*b+2*firstTax q w := by
  have hs := h.dimensions
  have ht := h.toEdgeResidual.params
  have he := splitRect R h.insideC
  rw [contacts_comm] at he
  have hx := h.exterior
  have hm := missingEq R (verts C)
  rw [←h.loss,show card (verts C)=2*b+s by omega] at hm
  have hn : card (free u v)=2*b+s+(w+d) := by omega
  have hb := splitExact (show b≤card (free u v) by omega)
  have hy := h.floor
  have hz := h.second
  have ee : chooseTwo (2*b+s)+b*(w+d)=splitValue (card (free u v)) b+chooseTwo (b+s) := by
    rw [hn] at hb ⊢
    have := twiceChoose (b+1)
    have := twiceChoose (2*b+s)
    have := twiceChoose (b+s)
    grind
  have ez : 2*chooseTwo (2*b+q+1)=2*chooseTwo (2*b+s)+d*(2*(2*b+s)+d-1) := by
    rw [show 2*b+q+1=2*b+s+d by omega]
    have := twiceChoose (2*b+s+d)
    have := twiceChoose (2*b+s)
    have h₀ : 2*(2*b+s)+d-1+1=2*(2*b+s)+d := by omega
    have := congrArg (d*·) h₀
    grind
  omega

theorem cap (hi : diffV (free u v) (verts C) i) : card (into R (verts C) i)≤p := by
  rw [h.count]; exact h.peak.2.2 C h.orbit.best i hi.1 hi.2

theorem charge :
    ∃ g J, J=forward g (into R (verts C) x) ∧
      (∀ i∈C, f (g i)=i) ∧ (∀ i∈C, g (f i)=i) ∧
      EndsCharge R (verts C) (into R (verts C) x) (forward f (into R (verts C) x)) J p := by
  rw [h.count]
  exact h.orbit.charge h.peak (by have := h.dimensions;omega) rfl rfl

theorem spacing : 2*p≤2*b+s := by
  obtain ⟨_,_,_,_,_,hc⟩ := h.charge
  have := cardMono (show inside (unionV _ _) (verts C) from
    fun _ hu => Or.elim hu (hc.inA _) (hc.inI _))
  rw [sizeDisjoint hc.leftGap,hc.marks,hc.left] at this
  have := h.dimensions
  omega

theorem chord (hk : 2*b+s=2*p+k) :
    8*chooseTwo p+8*p*k≤8*μ+max (8*k) ((k+1)*(k+1)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := h.charge
  rw [h.loss]; exact hc.chord (by have := h.dimensions;omega)
end EdgeCycle

end
end MixedForest
