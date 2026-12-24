import MixedForest.BillRates

/-! # Paired rows on the marked positions -/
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

def Confined (G : Graph n) (C : WalkList n) (A I B W : VSet n) :=
  ∀ y, W y → inside (into G (verts C) y) (unionV A (unionV I B))


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem pairOnMarks (hi : i∉C) (hj : j∉C) (he : adj G i j) :
    card (into G A i)+card (into G A j)≤p+w := by
  let T := forward f (into G A i)
  have ha : inside (into G A i) (verts C) := fun _ h => sp.cost.inA _ h.1
  have ht : inside T I := by
    rintro _ ⟨a,h,rfl⟩;rw [sp.ahead];exact ⟨_,h.1,rfl⟩
  have h₁ := sp.turn.rootSpacing sp.wide hi hj he rfl rfl
  have hr : inside (within T B) (verts C) := fun _ h => sp.cost.inI _ (ht _ h.1)
  have hs : apart (forward f (within T B)) (into G A j) := by
    rintro _ ⟨_,⟨⟨v,hv,rfl⟩,_⟩,rfl⟩ hj'
    exact h₁.2.1 _ ⟨ha _ hv,hv.2⟩ ⟨sp.cost.inA _ hj'.1,hj'.2⟩
  have hb : inside (forward f (within T B)) A := by
    rintro _ ⟨v,hv,rfl⟩;rw [←sp.behind];exact ⟨_,hv.2,rfl⟩
  have hh := cardMono (onUnion hb (show inside (into G A j) A from fun _ h => h.1))
  rw [sizeDisjoint hs,sp.turn.arcSize hr,sp.cost.marks] at hh
  have hu : card (diffV T B)≤w := by
    rw [←sp.breaks];exact cardMono (fun _ h => ⟨ht _ h.1,h.2⟩)
  have ht' := within_split T B
  have : card T=card (into G A i) := sp.turn.arcSize ha
  omega

theorem banRim (hi : i∉C) (hj : j∉C) (he : adj G i j)
    (hh : inside A (into G (verts C) i)) :
    card (into G (unionV I B) j)=0 := by
  have hu := (sp.turn.rootSpacing sp.wide hi hj he rfl rfl).1
  apply Nat.eq_zero_of_not_pos;intro ht
  obtain ⟨a,ha,he'⟩ := cardPos ht
  rcases ha with ha|ha
  · rw [sp.ahead] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    exact hu _ (.inl (hh _ hv)) (.inr ⟨sp.turn.step (sp.cost.inA _ hv),he'⟩)
  exact hu _ (.inr ⟨sp.cost.inJ _ ha,he'⟩) (.inl (hh _
    (by rw [←sp.behind];exact ⟨_,ha,rfl⟩)))

theorem clearMarks (hc : Confined G C A I B W) (hi : W i)
    (ha : card (into G (unionV I B) i)=0) :
    into G (verts C) i=into G A i := by
  funext j;apply propext
  refine ⟨fun h => ⟨(hc _ hi _ h).resolve_right ?_,h.2⟩,fun h => ⟨sp.cost.inA _ h.1,h.2⟩⟩
  intro hh
  have := hallCardPos (show into G (unionV I B) i j from ⟨hh,h.2⟩)
  omega
end Spine


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem fullMarks (hc : Confined G C A I B W) (hs : C.length+2<3*p)
    (hi : W i) (hh : p≤card (into G (verts C) i)) : A=into G (verts C) i := by
  have ha := h.trace.flagged h.peak (h.separation _ hi)
  have := h.trace.counts
  have he := h.trace.clearMarks hc hi (by omega)
  rw [he] at hh ⊢
  exact (insideEq (fun _ h => h.1 : inside (into G A i) A) (by rwa [h.trace.cost.marks])).symm

theorem pairAtFlag (hc : Confined G C A I B W) (hs : C.length+2<3*p)
    (hi : W i) (hj : W j) (he : adj G i j)
    (ht : 0<card (into G (unionV I B) i)) :
    card (into G (verts C) i)+card (into G (verts C) j)+p≤C.length := by
  have ha := (h.trace.flagged h.peak (h.separation _ hi)).2.2 ht
  have := h.trace.counts
  have hb : card (into G (verts C) j)<p := by
    apply Nat.lt_of_not_ge; intro hv
    have hn := h.trace.banRim (h.separation _ hj) (h.separation _ hi) (adjSym he)
      (by rw [←h.fullMarks hc hs hj hv];exact fun _ h => h)
    omega
  omega

theorem pairOfRows (hc : Confined G C A I B W) (hs : C.length+2<3*p)
    (hi : W i) (hj : W j) (he : adj G i j) :
    card (into G (verts C) i)+card (into G (verts C) j)+(3*p-C.length)≤2*p := by
  by_cases ht : 0<card (into G (unionV I B) i)
  · have := h.pairAtFlag hc hs hi hj he ht;omega
  by_cases hu : 0<card (into G (unionV I B) j)
  · have := h.pairAtFlag hc hs hj hi (adjSym he) hu;omega
  rw [h.trace.clearMarks hc hi (by omega),h.trace.clearMarks hc hj (by omega)]
  have := h.trace.pairOnMarks (h.separation _ hi) (h.separation _ hj) he
  have := h.trace.counts
  omega

theorem nonanchorLow (hc : Confined G C A I B W)
    (hl : subgraph H G) (hi : W i) (ha : card (into H A i)+k≤p) :
    card (into H (verts C) i)+min k (p-(1+(C.length-2*p+w)/2))≤p := by
  have hu := h.top hi
  by_cases ht : 0<card (into G (unionV I B) i)
  · have := (h.trace.flagged h.peak (h.separation _ hi)).2.2 ht
    have := fewerInto (verts C) i hl;omega
  have hh := h.trace.clearMarks hc hi (by omega)
  have hh' : inside (into H (verts C) i) (into H A i) := by
    rintro j ⟨hj,he⟩;refine ⟨?_,he⟩
    obtain ⟨e,he,h'⟩ := he
    have hv : into G (verts C) i j := ⟨hj,e,he,hl _ h'⟩
    rw [hh] at hv;exact hv.1
  have := cardMono hh';omega
end Scene

end
end MixedForest
