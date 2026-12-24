import MixedForest.AttachedPrice

/-! # Excluding both flanks of each contact -/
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


theorem Orbit.spliceTwo (h : Orbit G S C f) {a : Fin n} (ha : a∈C)
    (hx : diffV S (verts C) x) (hy : diffV S (verts C) y)
    (he : adj G x a) (hh : adj G y (f a)) (hne : x≠y) :
    hasPath G S (C.length+2) := by
  obtain ⟨R,hR,heq⟩ := h.top ha
  cases R with
  | nil => have := hR.best.1.1;simp at this
  | cons b R =>
    rw [hR.fromHead] at hh
    have hv := reversedAtFirst hR.best.1
    have hl := kpJoin (singletonOn hx.1) hv rfl rfl he (by
      intro v hm hn
      have h' : v∈a::b::R := by simpa only [verts,List.mem_cons,List.mem_reverse] using hn
      exact hx.2 ((List.mem_singleton.mp hm) ▸ (heq.mem_iff.mpr h')))
    have h₀ := pathSnoc hl (y:=y) (x:=b) (by
      rw [List.getLast?_append,List.getLast?_cons_of_ne_nil (by simp),List.getLast?_reverse];rfl)
      (adjSym hh) hy.1 (by
        simp only [List.mem_append,List.mem_cons,List.mem_reverse,List.not_mem_nil,or_false]
        rintro (rfl|h')
        · exact hne rfl
        exact hy.2 (heq.mem_iff.mpr (by simpa only [List.mem_cons] using h')))
    exact ⟨_,h₀,by simp [heq.length_eq]⟩

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem banAdjacent (hd : d=1) (hi : diffV (free u v) (verts C) i)
    (hj : diffV (free u v) (verts C) j) (ha : into R (verts C) i z)
    (he : adj R j (f z)) : False := by
  have hs := h.dimensions
  by_cases hi' : i=j
  · subst i; exact h.orbit.banNext (by omega) hj.1 hj.2 ha he
  have hh := h.orbit.spliceTwo ha.1 hi hj ha.2 he hi'
  rw [show C.length+2=2*b+q+2 by omega] at hh
  exact h.toEdgeResidual.avoidsPath hh

theorem flankBound (hg : ∀ i∈C, f (g i)=i)
    (hi : diffV (free u v) (verts C) i)
    (hj : into R (verts C) i j)
    (hf : unionV (forward f (into R (verts C) x)) (forward g (into R (verts C) x)) j) :
    d≠1 ∧ 2*p+card (into R (verts C) i)≤C.length+1 := by
  have hx : diffV (free u v) (verts C) x := ⟨h.peak.1,h.peak.2.1⟩
  have hl : 4≤C.length := by have := h.dimensions;omega
  rcases hf with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · exact ⟨fun hh => h.banAdjacent hh hx hi hz hj.2,by
      rw [h.count]
      exact h.orbit.touchCost hx.1 hx.2 hi.1 hi.2 hl hz hj.2⟩
  have h₁ := hg z hz.1
  refine ⟨fun hh => h.banAdjacent hh hi hx hj (by rw [h₁];exact hz.2),?_⟩
  obtain ⟨P,g',hb,hm,he,_⟩ := h.orbit.back
  have hx' : x∉P := fun he => hx.2 (hm.mem_iff.mpr he)
  have hi' : i∉P := fun he => hi.2 (hm.mem_iff.mpr he)
  have hv := permSupport hm
  have hz' : into R (verts P) x z := by rw [←hv];exact hz
  have ht : g' z=g z := by simpa only [h₁] using he (g z) hj.1
  rw [h.count,hv,hm.length_eq]
  exact hb.touchCost hx.1 hx' hi.1 hi' (by rw [←hm.length_eq];omega)
    hz' (by rw [ht];exact hj.2)

theorem closeRows (hg : ∀ i∈C, f (g i)=i) (hB : B=forward g (into R (verts C) x))
    (hI : I=forward f (into R (verts C) x))
    (hs : s≤2) (hd : d≤2) (hp : p=b) (hb : 3≤b)
    (he : b*(w+d)≤E+2) (hd' : d=2 → b*(w+d)≤E) :
    noCross R (diffV (free u v) (verts C)) (diffV (free u v) (verts C)) ∧
    ∀ i, diffV (free u v) (verts C) i →
      inside (into R (verts C) i) (diffV (verts C) (unionV I B)) := by
  have hh := h.dimensions
  subst I B
  by_cases hh' : d=1
  · rw [hh'] at he
    have hq := h.singletons hh' (by omega) (k:=2) (by omega) (by rw [hp];exact he)
    exact ⟨hq.1,fun i hi _ hj => ⟨hj.1,fun hv => (h.flankBound hg hi hj hv).1 hh'⟩⟩
  obtain ⟨_,hn,hf⟩ := h.saturation hd (by omega) hb hs (hd' (by omega))
  refine ⟨hn,?_⟩
  intro i hi j hj
  refine ⟨hj.1,?_⟩
  intro he
  have := (h.flankBound hg hi hj he).2
  have := hf _ hi
  have hq := h.toEdgeResidual.params
  have := h.stronger
  omega
end EdgeCycle

end
end MixedForest
