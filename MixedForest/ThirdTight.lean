import MixedForest.ColorAlignment

/-! # The two-unit excess forced at one odd component -/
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


theorem groupTwoParity (h : IsMixed F) (ha : atLeastFour F) (ho : F.sum%2=1) :
    ∃ k m, 0<k ∧ 0<m ∧ k%2=0 ∧ m%2=0 ∧ F.sum=k+m+3 ∧ contained F [k+2,m+1] := by
  obtain ⟨e,he,he'⟩ := h.2.2
  obtain ⟨o,hu,ho'⟩ := h.2.1
  have hp := List.perm_cons_erase he
  have hj := perm_total hp
  rw [List.sum_cons] at hj
  have hm : o∈F.erase e := (List.mem_cons.mp (hp.mem_iff.mp hu)).resolve_left (by omega)
  have hl := perm_total (List.perm_cons_erase hm)
  rw [List.sum_cons] at hl
  have := ha e he;have := ha o hu
  refine ⟨e-2,(F.erase e).sum-1,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 2≤e),Nat.sub_add_cancel (by omega : 1≤(F.erase e).sum)]
  simpa using cutGroups [[e],F.erase e] (F:=F) (by simpa using hp)

theorem ThirdCase.alternationImpossible (h : ThirdCase c F q b η 𝒯 G C x f p w μ)
    (ht : C.length=2*p) (hp : 3≤p) (hy : y∉C) (hne : x≠y)
    (hd : p≤card (into G (verts C) y)+1) : False := by
  have hi := h.space
  have hl := h.length
  obtain ⟨k,m,hk,hm,hk',hm',h₀,hs⟩ := groupTwoParity h.mixed h.sizes (by omega)
  have hx : outside (verts C) x := h.peak.2.1
  have hy' : without (outside (verts C)) x y := ⟨hy,hne.symm⟩
  obtain ⟨z,hz,hzy⟩ := cardPos (S:=without (without (outside (verts C)) x) y)
    (by have := h.width;have := removeOneCard hx;have := removeOneCard hy';omega)
  have hh : C.length=2*card (into G (verts C) x) := by rw [←h.count,ht]
  have ha := h.orbit.smallOffMark trivial h.peak.2.1 (by omega) hh trivial hy (by omega)
  obtain ⟨R,hr,hrG⟩ := extendRainbow h.repr.2.1
  exact h.avoids (rainbowContain hs (pairAlignment hr hrG h.orbit hx hy hz.1 hne hz.2.symm
    (Ne.symm hzy) (by omega) hk hm hk' hm' hh ha (by rwa [←h.count]) (by omega)))

theorem ThirdCase.exactContacts (h : ThirdCase c F 1 b η 𝒯 G C x f p w μ) : p=b := by
  have := h.first
  have := h.limited
  by_cases he : p=b
  · exact he
  obtain ⟨y,hy,hne,hd,_⟩ := h.secondary (by omega)
  have := h.toNoPairCase.params
  have := h.space
  exact (h.alternationImpossible (by omega) (by omega) hy hne hd).elim

end
end MixedForest
