import MixedForest.GapCost

/-! # Opening the rim at the color of the outside pair -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


theorem pairOnRim (hr : rep c G) (hc : cycleOn G (allV n) C)
    (hx : x∉C) (hy : y∉C) (_hne : x≠y) (hd : 2≤card (into G (verts C) x))
    (hs : NoString c (C.length+2))
    {e g : Edge n} (he : e∈edgeBetween x y) (hg : G g) (hcol : c g=c e) :
    cycleGraph C g := by
  apply Classical.byContradiction;intro hg'
  have hc' : cycleOn (swapIn c G e) (allV n) C := by
    refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
    intro f hf
    have hr' := hc.2.2.2 f hf
    exact .inr ⟨hr',fun h' => hg' (repInject hr.1 hr' hg (h'.trans hcol.symm) ▸ hf)⟩
  obtain ⟨u,v,hu,hv,hne'⟩ := twoVerts hd
  have hz : ∃ a∈C, adj (swapIn c G e) x a := by
    obtain ⟨a,ha,hm⟩ := hu.2
    obtain ⟨b,hb,hn⟩ := hv.2
    by_cases h : c a=c e
    · refine ⟨v,hv.1,b,hb,.inr ⟨hn,?_⟩⟩
      intro hh
      have h' := repInject hr.1 hm hn (h.trans hh.symm)
      subst b
      have := pairVertices ha;have := pairVertices hb
      grind
    exact ⟨u,hu.1,a,ha,.inr ⟨hm,h⟩⟩
  obtain ⟨a,ha,hm⟩ := hz
  exact hs _ (exchange hr e)
    (attachTwice hc' hy hx ha (adjSym ⟨e,he,.inl rfl⟩) hm)

theorem preserveOutside (hr : rep c G) {e g : Edge n} (hg : G g) (hcol : c g=c e)
    (hcy : cycleGraph C g) (hx : x∉C) (ha : adj G x i) :
    adj (swapIn c G e) x i := by
  obtain ⟨a,ha,hm⟩ := ha
  refine ⟨a,ha,.inr ⟨hm,?_⟩⟩
  intro he
  have hh := repInject hr.1 hm hg (he.trans hcol.symm)
  subst a
  have ht := endsCycle hcy
  exact hx (by have := pairVertices ha; rcases this with h|h
               · exact h.1 ▸ ht.1
               · exact h.2 ▸ ht.2)

theorem Orbit.noEdgeAtRow (h : Orbit G (allV n) C f) (hx : x∉C)
    (ha : adj (cycleGraph C) i j) (hi : adj G x i) : ¬adj G x j := by
  intro hj
  obtain ⟨e,he,hg⟩ := ha
  obtain ⟨P,a,b,hp,hq,hu,hv,he'⟩ := openAtEdge h.best.1 hg
  have hm : adj G x a ∧ adj G x b := by
    have := pairVertices he
    have := pairVertices he'
    grind
  have hc := pathPrepend hp hu hm.1 trivial (fun hh => hx (hq.mem_iff.mpr hh))
  have hs := kpClose hc (u:=x) (v:=b) rfl (by rw [List.getLast?_cons_of_ne_nil hp.1];exact hv)
    (adjSym hm.2) (by have := h.best.1.1;rw [List.length_cons,←hq.length_eq];omega)
  have := h.best.2 _ hs
  rw [List.length_cons,←hq.length_eq] at this
  omega

def Scattered (A : VSet n) (P : WalkList n) :=
  ∀ x y, A x → A y → ¬adj (pathGraph P) x y

structure TailOpening (G H : Graph n) (C P : WalkList n) (x y : Fin n) : Prop where
  hp : pathOn H (allV n) P
  perm : C.Perm P
  join : adj H x y
  spokes : ∀ i, adj G x i → adj H x i
  other : ∀ i, adj G y i → adj H y i
  arc : subgraph (pathGraph P) (cycleGraph C)

theorem openTail (hr : rep c G) (hc : cycleOn G (allV n) C)
    (hx : x∉C) (hy : y∉C) (hne : x≠y) (hd : 2≤card (into G (verts C) x))
    (hs : NoString c (C.length+2)) :
    ∃ H P, rep c H ∧ TailOpening G H C P x y := by
  obtain ⟨e,he⟩ := pairExists hne
  obtain ⟨g,hg,hu⟩ := hr.2 e
  have hm : e∈edgeBetween x y := by simp [he]
  have hh := pairOnRim hr hc hx hy hne hd hs hm hg hu
  have hr' : cycleOn (cycleGraph C) (allV n) C :=
    ⟨hc.1,hc.2.1,hc.2.2.1,fun _ h => h⟩
  obtain ⟨P,hP,hq,he'⟩ := breakCycle hr' g
  refine ⟨swapIn c G e,P,exchange hr e,⟨hP.1,hP.2.1,hP.2.2.1,?_⟩,hq,
    ⟨e,hm,.inl rfl⟩,fun _ => preserveOutside hr hg hu hh hx,
    fun _ => preserveOutside hr hg hu hh hy,hP.2.2.2⟩
  intro a ha
  have hs := hc.2.2.2 _ (hP.2.2.2 _ ha)
  exact .inr ⟨hs,fun h' => he' (repInject hr.1 hs hg (h'.trans hu.symm) ▸ ha)⟩

end
end MixedForest
