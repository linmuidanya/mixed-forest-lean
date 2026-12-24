import MixedForest.HighShort

/-! # Rotating endpoints inside a large component -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {B C : VSet n} {l : Nat}

theorem pendantConnected (hc : connected G B) (hx : B x) (hh : degreeIn G B x = 1) :
    connected G (without B x) := by
  rw [←intoEq G hx] at hh
  obtain ⟨z,hz⟩ := cardPos (S:=into G B x) (by omega)
  have hz' : without B x z := ⟨hz.1,(adjNe hz.2).symm⟩
  obtain ⟨C,hC,hzC⟩ := componentAt G hz'
  have hi : inside B (fun v => v=x ∨ C v) := by
    refine propagate (T:=fun v => v=x ∨ C v) hc hx (.inl rfl) ?_
    intro u v hu _ hv had
    by_cases h : v=x
    · exact .inl h
    right
    rcases hu with rfl|hu
    · have h' := equalSingle (show into G B _ v from ⟨hv,had⟩) hz (Nat.le_of_eq hh)
      exact h'.symm ▸ hzC
    exact hC.2.2 _ _ hu ⟨hv,h⟩ had
  have he : without B x=C := by
    funext v;apply propext
    exact ⟨fun h => (hi _ h.1).resolve_left h.2,hC.1 _⟩
  rw [he];exact hC.2.1

theorem largePendant (hc : connected G B) (hx : B x)
    (hs : N ≤ card B) (hh : degreeIn G B x=1) (hd : 5 ≤ d)
    (hn : 2*d ≤ N) (hn' : N ≤ 2*d+1)
    (hr : ∀ v, B v → v ≠ x → d ≤ degreeIn G B v) :
    hasPath G (allV n) N := by
  have hi := removeOneCard hx
  by_cases hz : N ≤ card (without B x)
  · have he := pendantConnected hc hx hh
    rw [←intoEq G hx] at hh
    obtain ⟨y,hy⟩ := cardPos (S:=into G B x) (by omega)
    let T : VSet n := fun z => z=y
    have hT : card T=1 := wingSingleton y
    refine longComponent (T:=T) (d:=d) (by omega) he hz (by omega) ?_ ?_
    · intro v hv _
      have := hr _ hv.1 hv.2
      have := (awayDegree G hx hv.1 hv.2).1
      omega
    intro v hv hn
    exact ⟨Nat.le_trans (hr _ hv.1 hv.2) ((awayDegree G hx hv.1 hv.2).2
      (fun had => hn (equalSingle ⟨hv.1,had⟩ hy (Nat.le_of_eq hh)))),by omega⟩
  have hu : card B=N := by omega
  have hq := pendantCycle (by omega) (by omega) hx hh hr
  rw [←intoEq G hx] at hh
  obtain ⟨y,hy,ha⟩ := cardPos (S:=into G B x) (by omega)
  obtain ⟨P,hP,hhd,hl⟩ := pathOrder hq (show without B x y from ⟨hy,(adjNe ha).symm⟩)
    (l:=card (without B x)) (by omega) (by omega)
  have hp := pathPrepend (pathWiden hP (T:=allV n) (fun _ _ => trivial)) hhd ha trivial
    (fun h => (hP.2.2.1 _ h).2 rfl)
  exact ⟨_,hp,by simp [hl,hi,hu]⟩

theorem High.inComponent (h : High G N d S T) (hc : component G S B) (hx : B x)
    (hd : 5 ≤ d) :
    (¬T x → d ≤ degreeIn G B x) ∧
    (T x → card T ≤ degreeIn G B x ∧ d+card T ≤ degreeIn G B x+5) ∧
    1 ≤ degreeIn G B x := by
  rw [componentDegree hc hx]
  have h0 : T x → 1 ≤ card T := fun h => by have := removeOneCard h;omega
  have h1 := h.regular x (hc.1 _ hx)
  have h2 := h.except x
  by_cases ht : T x
  · have := h0 ht;have := h2 ht
    exact ⟨h1,fun _ => by omega,by omega⟩
  exact ⟨h1,fun h => (ht h).elim,by have := h1 ht;omega⟩

theorem High.ordinaryEnd (h : High G N d S T) (hc : component G S B) (hd : 5 ≤ d) :
    ∃ x y l, pathTerm G B x l y ∧ maximumLength G B l ∧ ¬T x ∧ d+1 ≤ l := by
  obtain ⟨a,ha⟩ := hc.2.1.1
  obtain ⟨x,y,l,hp,hm⟩ := longestEnds G ha
  have hx := h.inComponent hc hp.flip.mem hd
  have hℓ := hp.flip.degree (hm.fixed _)
  by_cases ht : T x
  · obtain ⟨z,hz,hz'⟩ := hp.escape (hm.fixed _) (T:=T)
      (fun v hv htv => ((h.inComponent hc hv hd).2.1 htv).1) (.inl ⟨ht,by omega⟩)
    have he := (h.inComponent hc hz.mem hd).1 hz'
    have := hz.degree (hm.fixed _)
    exact ⟨_,_,_,hz.flip,hm,hz',by omega⟩
  exact ⟨_,_,_,hp,hm,ht,by have := hx.1 ht;omega⟩


theorem High.componentBound (h : High G N d S T) (hc : component G S B)
    (hd : RestoreData N d q b η) (hno : ¬hasPath G (allV n) N) :
    card B < N := by
  have ⟨h1,h2,h3,_,_,_,h5,_⟩ := hd.range
  apply Nat.lt_of_not_ge;intro hs
  obtain ⟨x,y,l,hp,hm,hx,hl⟩ := h.ordinaryEnd hc h1
  have hl' : l<N := by
    apply Nat.lt_of_not_ge; intro h
    obtain ⟨P,hP,he⟩ := hp.copyLen (by omega) h
    exact hno ⟨_,pathWiden hP (fun _ _ => trivial),he⟩
  have hr := (h.inComponent hc hp.flip.mem h1).1 hx
  have ha := sumOrSpans hc.2.1 hp hm (by omega)
  have hy : T y := by
    apply Classical.byContradiction;intro hy
    have := (h.inComponent hc hp.mem h1).1 hy;omega
  have he : ¬∃ a, T a ∧ (B a → card T < degreeIn G B a) := by
    intro h'
    obtain ⟨z,hz,hz'⟩ := hp.escape (hm.fixed _) (T:=T)
      (fun v hv ht => ((h.inComponent hc hv h1).2.1 ht).1) (.inr h')
    have := sumOrSpans hc.2.1 hz hm (by omega)
    have := (h.inComponent hc hz.mem h1).1 hz'
    omega
  have hb := (h.inComponent hc hp.mem h1).2.1 hy
  have hz : degreeIn G B y ≤ card T := Nat.le_of_not_gt fun ht => he ⟨y,hy,fun _ => ht⟩
  have hh : d=5 := by omega
  have := h5 hh
  have ht := removeOneCard hy
  by_cases hc1 : card T=1
  · exact hno (largePendant hc.2.1 hp.mem hs (by omega) h1 h2 h3
      (fun v hv hne => (h.inComponent hc hv h1).1
        (fun ht => hne (equalSingle ht hy (by omega)))))
  by_cases hc2 : card T=2
  · obtain ⟨z,hz',hdeg⟩ := h.twice hh hc2
    exact he ⟨z,hz',fun h => by rw [componentDegree hc h];omega⟩
  have hd' := h.finalDeg _ hy
  have hno' := noLongerEnd hno hp (by omega)
  omega

end
end MixedForest
