import MixedForest.Reselect

/-! # One optimal reserve and a component stable under a second ban -/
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

variable {s : Nat}

structure CoreJoin (c : Coloring n) (F : List Nat) (q b η k s w : Nat)
    (G : Graph n) (U W : VSet n) (R : Graph n) (L : VSet n) (u v : Fin n) : Prop where
  kept : Kept c F q b η k s w G U W
  saved : Preserved c G U u v R L


theorem keptNumbers (hq : 5≤q) (hb : 2*q≤b+1) (hk : k=2*b+q+1) (hs : s=b+q/2) :
    10≤s ∧ 2*s+1≤k ∧ k≤2*s+2 ∧ 5≤retainP q ∧ k+retainR q=s+retainP q+b := by
  unfold retainP retainR
  omega

theorem Kept.cycle (h : Kept c F q b η k s w G U W) {Z : List Nat} (hz : Z.length≤2) :
    hasCycle (EvenForest.discard c G Z) U (card U) := by
  have ⟨hs,_,hk,hp,_⟩ := keptNumbers h.many h.budget h.index h.level
  have hl := h.lower
  have hu := h.upper
  apply Classical.byContradiction;intro hn
  obtain ⟨j,A,hc,hi,ha,hA,ht⟩ := cycleObstruction (by omega) hn
  obtain ⟨x,hx⟩ := cardPos ha
  have := degreeBanIn h.full.1 x U Z
  have := h.minD _ (hA _ hx);have := ht _ hx
  have hG := minCharge hA (k:=s+1) (fun x hx => h.minD x (hA x hx))
  have hR := lowCharge hA ht
  have he := monoCount (H:=G) (G:=EvenForest.discard c G Z) (fun _ h => h.1) (diffV U A)
  have hS := discardLoss h.full.1 U Z
  have hB := discardLoss h.full.1 A Z
  have := Nat.mul_le_mul_right (card A) (show j≤s by omega)
  rw [Nat.add_mul,Nat.one_mul] at hG;omega

theorem Kept.pick (h : Kept c F q b η k s w G U W) :
    ∃ R L u v, CoreJoin c F q b η k s w G U W R L u v := by
  obtain ⟨x,y,hx,hy,hn⟩ := twoVerts (A:=W) (by have := h.rows;have := h.wide;omega)
  obtain ⟨R,u,v,hr⟩ := getReserved c
    (A:=outside U) ⟨_,_,h.off x hx,h.off y hy,hn⟩
  have hc := h.cycle (Z:=[col c u v]) (by simp)
  have hd : 1≤card U := by have := h.lower;have := h.level;have := h.budget;have := h.many;omega
  obtain ⟨z,hz⟩ := cardPos hd
  obtain ⟨P,hp,_,hl⟩ := pathOrder hc hz hd (Nat.le_refl _)
  have hj := pathVertexConnected (pathWiden hp (T:=allV n) (by simp [inside,allV]))
  rw [equalSupport hp.2.2.1 (by rw [cardList hp.2.1,hl])] at hj
  obtain ⟨H,L,hh⟩ := hr.preserve h.full hj
  exact ⟨H,L,u,v,h,hh⟩

namespace CoreJoin
variable (h : CoreJoin c F q b η k s w G U W R L u v)
include h

theorem holdDegree (x : Fin n) (hx : U x) : s≤degreeIn R U x := by
  have h₁ := degreeBanIn h.kept.full.1 x U [col c u v]
  have h₂ := degreeMono (show inside U U from fun _ h => h)
    (G:=EvenForest.discard c G [col c u v]) (H:=R) (fun e he hi => h.saved.hold e ⟨he,hi⟩) x
  have := h.kept.minD x hx
  simp at h₁;omega

theorem holdPrice :
    splitValue (card U) s + chooseTwo (retainP q-1) ≤ countIn R U := by
  have h₁ := discardLoss h.kept.full.1 U [col c u v]
  have h₂ : countIn (EvenForest.discard c G [col c u v]) U ≤ countIn R U :=
    monoSize (fun e he => ⟨h.saved.hold _ he,he.2⟩)
  have := h.kept.excess
  simp at h₁;omega

theorem staysCyclic (i : Nat) : hasCycle (EvenForest.discard c R [i]) U (card U) := by
  obtain ⟨P,hP,hL⟩ := h.kept.cycle (Z:=[col c u v,i]) (by simp)
  refine ⟨P,⟨hP.1,hP.2.1,hP.2.2.1,?_⟩,hL⟩
  intro e he
  obtain ⟨hg,hc⟩ := hP.2.2.2 e he
  have hv := cycleV he
  exact ⟨h.saved.hold _ ⟨⟨hg,by simp at hc ⊢;exact hc.1⟩,hP.2.2.1 _ hv.1,hP.2.2.1 _ hv.2⟩,
    fun h => hc (List.mem_cons_of_mem _ h)⟩

theorem noLong : ¬hasPath R (free u v) (k+1) :=
  fun hp => h.kept.avoids (pathAndPair h.saved.full h.saved.pair h.kept.pair hp
      (by rw [h.kept.order]))

end CoreJoin

end
end MixedForest
