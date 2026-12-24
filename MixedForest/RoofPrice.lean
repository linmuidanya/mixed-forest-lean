import MixedForest.RegularShift

/-! # Charging all forbidden rows, with the sharp two-slot fallback -/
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

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}
variable {h0 π g0 ν α β γ k₀ : Nat}

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem turnBack (hp : Peak G (allV n) C x) (hy : y∉C) : card (into G B y) ≤ 1 := by
  obtain ⟨P,g,hP,hg⟩ := sp.flipped hp
  have hp' : Peak G (allV n) P x := by
    refine ⟨trivial,hg.out,?_⟩
    rw [←permSupport hP];exact hp.2.2
  exact (hg.flagged hp' (fun hv => hy (hP.mem_iff.mpr hv))).1

theorem lastOnRight (hl : C.length=2*p+w) : inside (diffV B I) (forward f I) := by
  obtain ⟨Q,g,og,hm,_,hb⟩ := sp.turn.back
  rintro i ⟨hi,hI⟩
  have hm' := sp.cost.inJ _ hi
  have ht : g i∈C := hm.mem_iff.mpr (og.step (hm.mem_iff.mp hm'))
  refine ⟨_,?_,hb i hm'⟩
  apply Classical.byContradiction;intro h
  have hA : ¬A (g i) := fun ha => hI (by rw [sp.ahead];exact ⟨_,ha,hb _ hm'⟩)
  have hB : ¬B (g i) := fun hb' => sp.cost.rightGap i
    (by rw [←sp.behind];exact ⟨_,hb',hb _ hm'⟩) hi
  have := hallCardPos (show depths C A I B (g i) from
    ⟨ht,fun h' => h'.elim hA (fun h' => h'.elim h hB)⟩)
  have := sp.counts;omega

theorem lastRim (hp : Peak G (allV n) C x) (hy : y∉C)
    (hl : C.length=2*p+w) : card (into G (unionV I B) y)≤1 := by
  by_cases h : ∃ i, I i ∧ adj G y i
  · obtain ⟨i,hi,he⟩ := h
    have ht := (sp.turn.flankHit sp.anchor sp.ahead sp.out hy sp.wide
      rfl ⟨sp.cost.inI _ hi,he⟩ hi).2
    refine Nat.le_trans (cardMono ?_) (sp.flagged hp hy).1
    rintro z ⟨hz,h'⟩
    refine ⟨?_,h'⟩
    apply Classical.byContradiction;intro hn
    have hzB := hz.resolve_left hn
    exact ht _ ⟨sp.cost.inJ _ hzB,h'⟩ (sp.lastOnRight hl _ ⟨hzB,hn⟩)
  refine Nat.le_trans (cardMono ?_) (sp.turnBack hp hy)
  rintro z ⟨hz,h'⟩
  exact ⟨hz.resolve_left (fun hi => h ⟨_,hi,h'⟩),h'⟩
end Spine
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem requiredPrice {j : Nat} (hh : subgraph H G) (hy : W y)
    (hd : card (into H A y)+rowNeed (b+q) (2*q) j≤b) :
    card (into H (verts C) y)+roofRate q b C.length w j≤b := by
  have ht := h.separation _ hy
  have := h.outerTotal y hh
  have := h.oneOutside ht
  have hs := h.trace.flagged h.peak ht
  have h₀ := fewerInto (verts C) y hh
  have := h.top hy
  have hr : card (into G (unionV I B) y)≤(if C.length=2*b+w then 1 else 2) := by
    split
    · exact h.trace.lastRim h.peak ht ‹_›
    · exact hs.2.1
  simp only [roofRate]
  by_cases hn : 0<card (into G (unionV I B) y)
  · have := hs.2.2 hn;omega
  omega
end Roof

def roofPairTest (n q b η ℓ d w j : Nat) : Prop :=
  let g := deepMax b ℓ w
  let k := rowNeed (b+q) (2*q) j
  let a := roofRate q b ℓ w j
  let π := priceUnit d b ℓ a (roofPair q b ℓ)
  let total := 2*(roofCost n q b η ℓ w + roofBan η w)
  RowFee ℓ d b a (roofPair q b ℓ) (roofDiscount b q) π ∧
    (total+(π-2*(k-g))*(b-w) < π*(n-ℓ+(b-w)+1-j) ∨
      (g=2 ∧ k=2 ∧ total+(π-2*(k-1))*(b-w) < π*(n-ℓ+(b-w)+1-j-2)))

instance : Decidable (roofPairTest n q b η ℓ d w k) := by unfold roofPairTest;dsimp only;infer_instance

def pairTester : RateProbe := fun n q b η ℓ d _ w =>
  decide (ℓ≤2*b+2) || (decide (roofBase n q b η ℓ d w) &&
    eachBelow (b+q-2) (fun i => decide (roofPairTest n q b η ℓ d w (i+3))))

set_option maxHeartbeats 10000000 in
theorem runTwo : lastTest pairTester 2 0=true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem runThree : lastTest pairTester 3 0=true := by decide +kernel
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem pairPrices :
    roofBase n q b η C.length d w ∧
    ∀ j,3≤j → j≤b+q → roofPairTest n q b η C.length d w j := by
  have hh : lastTest pairTester q 0=true := by
    have := h.multiple
    have := h.few
    rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
    · exact runTwo
    · exact runThree
  have hu := h.useLast (a:=0) rfl hh
  simp only [pairTester,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨ha,hb⟩ := hu.resolve_left (by have := h.high;omega)
  refine ⟨ha,?_⟩
  intro j hj hs
  have := eachBelow.atIndex hb (m:=j-3) (by omega)
  rwa [show j-3+3=j by omega,decide_eq_true_eq] at this
end Roof
namespace Roof
variable (h : Roof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem regularRate (hh : subgraph H G) (hi : middleRows I B i) (hk : card (into H A i)+k≤b) :
    card (into H (diffV (verts C) I) i)+(k-deepMax b C.length w)≤b := by
  have hs := h.trace.spareLimit (Y:=depths C A I B) (fun _ h => h)
    h.trace.residual (i:=i) (.inr hi)
  have hx := h.trace.centralLoss hh hi
  have := fewerInto (depths C A I B) i hh
  have := h.trace.counts
  have := h.trace.cost.regular i hi.1 hi.2
  have := fewerInto (diffV (verts C) I) i hh
  have := intoMono G i (diff_in (verts C) I)
  unfold deepMax;omega

theorem roomy (ht : Trimmed G H ν) (hc : ν≤roofBan η w) :
    Roomy H A (regularPool C I B) (b+q) (2*q) := by
  apply Classical.byContradiction;intro hn
  have hv : n-C.length+(b-w)≤card (within (regularPool C I B) (regularPool C I B))+0 := by
    rw [←h.trace.poolSize];exact cardMono (fun _ h => ⟨h,h⟩)
  obtain ⟨j,Y,Y₀,hj,hj',hy,hy',_,_,hp,hg⟩ := h.trace.roomLoss hn hv
  have hf := h.pairPrices.2 j hj hj'
  simp only [roofPairTest] at hf
  have ha := h.limits
  have hn' := fun (i : Fin n) (hi : W i) (hh : Y i) => h.requiredPrice ht.1 hi (hg i (.inl hh))
  rcases hf with ⟨hf,hf'|⟨hu,hk,hf'⟩⟩
  · have hm := h.combineBills (t:=n-C.length+(b-w)+1-j) (by omega) ht hf (h.lightNormal ht)
      h.discount h.edge hy hn' hy' (fun i hh => h.regularRate ht.1 (hy' _ hh) (hg i (.inr hh))) (by omega)
    unfold roofCost at hf'
    omega
  obtain ⟨T,hT,hu'⟩ := h.regularAllowance hu ht.1
  have hY : inside (diffV Y₀ T) (middleRows I B) := fun i hi => hy' i hi.1
  have h₁ : ∀i,diffV Y₀ T i → card (into H (diffV (verts C) I) i)+
      (rowNeed (b+q) (2*q) j-1)≤b := by
    intro i hi;rw [hk];exact hu' i (hY _ hi) hi.2 (by have := hg i (.inr hi.1);omega)
  have hm := h.combineBills (t:=n-C.length+(b-w)+1-j-2) (by omega) ht hf
    (h.lightNormal ht) h.discount h.edge hy hn' hY h₁ (by have := cardAfter Y₀ T;omega)
  unfold roofCost at hf'
  omega
end Roof

end
end MixedForest
