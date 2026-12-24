import MixedForest.FullNeighbor

/-! # Packing a five and a four on the six-cycle -/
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


theorem Orbit.expose (h : Orbit G (allV n) C f) (hi : i∈C) :
    ∃ P, pathOn G (allV n) P ∧ C.Perm P ∧ P.head?=some (f i) ∧ P.getLast?=some i := by
  obtain ⟨L,hL,hp⟩ := h.top hi
  have ht := hL.spin (L:=[i]) (R₁:=L)
  have hl := hL.best.1.1
  refine ⟨_,(openCycle ht.best.1).1,hp.trans (List.perm_append_comm (l₁:=[i]) (l₂:=L)),?_,by simp⟩
  cases L with
  | nil => simp at hl
  | cons j L => rw [hL.fromHead];rfl

theorem lineCut54 (hp : pathOn G (allV n) P) (hl : P.length=6)
    (hx : x∉P) (hy : y∉P) (hz : z∉P) (hne : z≠x) (hn : z≠y)
    (he : adj G x y) (hi : P.head?=some i) (hj : P.getLast?=some j)
    (ha : adj G x i) (hb : adj G z j) :
    Packs G (allV n) [5,4] := by
  obtain ⟨L,Q,a,rfl,h₁,h₂,h₃,hL,hQ⟩ := cutAfterHead hp hi (by decide : 0<3) (by omega)
  have hh : Q.getLast?=some j := by
    have ht := hQ.1
    cases Q with
    | nil => contradiction
    | cons a Q => simpa [List.getLast?_append] using hj
  have hd := splitDifferent hp.2.1
  have h := prefixSegments hL (pathReverse hQ) (fun _ h1 h2 => hd _ h1 (List.mem_reverse.mp h2))
    (by simpa using hz) (by simpa using hx) (by simpa using hy) hne hn he h₂
    (List.head?_reverse.trans hh) ha hb
  rw [List.length_append] at hl
  rwa [h₁,List.length_reverse,show Q.length=3 by omega] at h

theorem Orbit.attach54 (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : active G (verts C) y) (hz : active G (verts C) z)
    (hne : z≠x) (hn : z≠y) (he : adj G x y)
    (hp : card (into G (verts C) x)=2) (hc : C.length=6) :
    Packs G (allV n) [5,4] := by
  obtain ⟨h₀,h₁⟩ := h.pairedSix hx hy he rfl hp hc
  obtain ⟨i,hi,ha⟩ := hz.2
  obtain ⟨j,hj,hij⟩ := h₀ i hi
  have ht := h₁ j hj
  rcases hij with rfl|rfl|rfl
  · obtain ⟨L,hL,hπ⟩ := h.top hj.1
    have hl : (i::L).length=6 := hπ.length_eq.symm.trans hc
    obtain ⟨P,Q,a,h₂,h₃,h₄,h₅,hP,hQ⟩ :=
      cutAfterHead (openCycle hL.best.1).1 rfl (by decide : 0<3) (by omega)
    rw [h₂] at hL hπ hl
    have ht' : adj G x a := by
      have he' := hL.jumpHead h₄ h₅
      rw [h₃] at he'
      rw [←he'];exact ht.2
    have hπ' := hπ.trans List.perm_append_comm
    have hd := splitDifferent hL.best.1.2.1
    have hh := prefixSegments hQ hP (fun _ h1 h2 => hd _ h2 h1)
      (fun hv => hz.1 (hπ'.mem_iff.mpr hv)) (fun hv => hx (hπ'.mem_iff.mpr hv))
      (fun hv => hy.1 (hπ'.mem_iff.mpr hv)) hne hn he h₅ h₄ ht' ha
    rw [List.length_append] at hl
    rwa [h₃,show Q.length=3 by omega] at hh
  · obtain ⟨P,hP,hπ,hb,hd⟩ := h.expose hj.1
    exact lineCut54 (pathReverse hP) (by rw [List.length_reverse,←hπ.length_eq,hc])
      (by simpa [←hπ.mem_iff] using hx) (fun hh => hy.1 (hπ.mem_iff.mpr (List.mem_reverse.mp hh)))
      (fun hh => hz.1 (hπ.mem_iff.mpr (List.mem_reverse.mp hh))) hne hn he
      (List.head?_reverse.trans hd) (List.getLast?_reverse.trans hb) hj.2 ha
  obtain ⟨P,hP,hπ,hb,hd⟩ := h.expose hi
  exact lineCut54 hP (hπ.length_eq.symm.trans hc) (fun hh => hx (hπ.mem_iff.mpr hh))
    (fun hh => hy.1 (hπ.mem_iff.mpr hh)) (fun hh => hz.1 (hπ.mem_iff.mpr hh))
    hne hn he hb hd ht.2 ha

end
end MixedForest
