import MixedForest.LaterApart

/-! # Opening the side of a cut vertex -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {A B C : VSet n}

def plusRoot (A : VSet n) (v : Fin n) : VSet n := fun x => x=v ∨ A x

theorem rootDrop (h : ¬A v) : without (plusRoot A v) v=A := by
  funext x;apply propext
  exact ⟨fun hx => hx.1.resolve_left hx.2,fun hx => ⟨.inr hx,fun e => h (e ▸ hx)⟩⟩

theorem rootedCard (h : ¬A v) : card (plusRoot A v)=card A+1 := by
  have hh := removeOneCard (X:=plusRoot A v) (x:=v) (.inl rfl)
  rw [rootDrop h] at hh;omega

theorem partRoot (h : component G (without (allV n) v) A)
    (hc : connected G (allV n)) : ∃ x, A x ∧ adj G v x := by
  let T : VSet n := fun z => z=v
  have ht : outside T=without (allV n) v := by
    funext x;apply propext;exact ⟨fun hx => ⟨trivial,hx⟩,fun hx => hx.2⟩
  have hu : 0<card T := by
    have hi : inside (verts [v]) T := by intro x hx;simpa [verts,T] using hx
    have := cardMono hi;rw [cardList (by simp)] at this;simp at this;omega
  obtain ⟨x,hx,y,hy,he⟩ := partTouches hc hu (ht.symm ▸ h)
  change y=v at hy;subst y
  exact ⟨x,hx,adjSym he⟩

theorem partDegree (h : component G (without (allV n) v) A) (hu : A u) :
    deg G u=degreeIn G A u + if adj G v u then 1 else 0 := by
  have he := eraseDegree G (S:=allV n) (x:=v) (y:=u) trivial trivial (h.1 _ hu).2
  rw [ambientDegree,←componentDegree h hu] at he
  exact he

theorem rootDegree (h : component G (without (allV n) v) A) (hu : A u) :
    degreeIn G (plusRoot A v) u=deg G u := by
  rw [eraseDegree G (.inl rfl : plusRoot A v v) (.inr hu) (h.1 _ hu).2,
    rootDrop (fun hv => (h.1 _ hv).2 rfl),partDegree h hu]

theorem rootedConnected (h : component G (without (allV n) v) A) (hx : A x)
    (he : adj G v x) : connected G (plusRoot A v) := by
  have h₁ (y) (hy : A y) :
      ∃ P, pathOn G (plusRoot A v) P ∧ P.head?=some v ∧ P.getLast?=some y := by
    obtain ⟨P,hp,hu,hw⟩ := h.2.1.2 x y hx hy
    have hh := pathPrepend (pathWiden hp (T:=plusRoot A v) (fun _ h => .inr h))
      hu he (.inl rfl) (fun hv => (h.1 _ (hp.2.2.1 _ hv)).2 rfl)
    exact ⟨_,hh,rfl,by rw [List.getLast?_cons_of_ne_nil hp.1];exact hw⟩
  refine ⟨⟨v,.inl rfl⟩,?_⟩
  rintro y z (rfl|hy) (hz|hz)
  · subst z;exact ⟨_,singletonOn (.inl rfl),rfl,rfl⟩
  · exact h₁ z hz
  · subst z;obtain ⟨P,hp,hl,ht⟩ := h₁ y hy
    exact ⟨_,pathReverse hp,List.head?_reverse.trans ht,List.getLast?_reverse.trans hl⟩
  obtain ⟨P,hp,hl,ht⟩ := h.2.1.2 y z hy hz
  exact ⟨_,pathWiden hp (fun _ h => .inr h),hl,ht⟩

theorem cutMinimum (h : component G (without (allV n) v) A) (hd : ∀ z, d≤deg G z) :
    d ≤ card A ∧ ∀ z, A z → d-1 ≤ degreeIn G A z := by
  have hh (z) (hz : A z) : d-1≤degreeIn G A z := by
    have := hd z;rw [partDegree h hz] at this;split at this <;> omega
  obtain ⟨z,hz⟩ := h.2.1.1
  exact ⟨by have := hh _ hz;have := degree_lt_card G hz;omega,hh⟩

theorem rootShort (h : component G (without (allV n) v) A)
    (hc : connected G (allV n)) (hd : ∀ z, d≤deg G z) (h0 : 5≤d) (hl : card A<2*d) :
    ∃ P, pathOn G (plusRoot A v) P ∧ P.head?=some v ∧ P.length=card A+1 := by
  obtain ⟨x,hx,he⟩ := partRoot h hc
  have h₁ := (cutMinimum h hd).1
  have h₂ := rootedCard (A:=A) (v:=v) (fun hv => (h.1 _ hv).2 rfl)
  have hh : plusRoot A v v := .inl rfl
  have h₃ : 1 ≤ degreeIn G (plusRoot A v) v := by
    rw [←intoEq G hh]
    have ht : inside (verts [x]) (into G (plusRoot A v) v) := by
      intro y hy;have : y=x := by simpa [verts] using hy
      subst y;exact ⟨.inr hx,he⟩
    have := cardMono ht;rw [cardList (by simp)] at this;exact this
  rw [←h₂]
  apply oneRooted (d:=d) (by omega) (by omega) hh h₃
  intro u hu hu'
  rw [rootDegree h (hu.resolve_left hu')];exact hd u


theorem rootLong (h : component G (without (allV n) v) A)
    (hc : connected G (allV n)) (hd : ∀ z, d≤deg G z) (h0 : 4≤d) (hl : 2*d≤card A) :
    hasPath G (plusRoot A v) (2*d+1) := by
  obtain ⟨x,hx,he⟩ := partRoot h hc
  have hv : ¬A v := fun hv => (h.1 _ hv).2 rfl
  have hT : ∀ y, card (verts [y] : VSet n)=1 := fun y => cardList (by simp)
  by_cases ha : 2≤degreeIn G (plusRoot A v) v
  · apply regularPath (T:=verts [v]) (rootedConnected h hx he) (by rw [rootedCard hv];omega)
    · intro z _ hz
      have : z=v := by simpa [verts] using hz
      subst z;rw [hT];omega
    intro z hz hz'
    rw [rootDegree h (hz.resolve_left (by simpa [verts] using hz'))]
    exact hd z
  have h₁ : ∀ u, A u → u≠x → d≤degreeIn G A u := by
    intro u hu hu'
    have hn : ¬adj G v u := by
      intro h'
      rw [←intoEq G (show plusRoot A v v from .inl rfl)] at ha
      have ht : inside (verts [u,x]) (into G (plusRoot A v) v) := by
        intro y hy;simp [verts] at hy
        rcases hy with rfl|rfl
        · exact ⟨.inr hu,h'⟩
        exact ⟨.inr hx,he⟩
      have := cardMono ht;rw [cardList (by simp [hu'])] at this
      exact ha this
    have := hd u;simpa [partDegree h hu,hn] using this
  have hmm := (cutMinimum h hd).2 _ hx
  by_cases hs : 2*d+1≤card A
  · obtain ⟨P,hp,hw⟩ := regularPath (T:=verts [x]) h.2.1 hs
      (by intro u _ hu;have : u=x := by simpa [verts] using hu
          subst u;rw [hT];omega)
      (fun u hu hu' => h₁ u hu (by simpa [verts] using hu'))
    exact ⟨P,pathWiden hp (fun _ h => .inr h),hw⟩
  obtain ⟨P,hp,hw,hh⟩ := oneRooted (by omega) (by omega) hx (by omega) h₁
  have hh' := pathPrepend (pathWiden hp (T:=plusRoot A v) (fun _ h => .inr h)) hw
    he (.inl rfl) (fun ht => hv (hp.2.2.1 _ ht))
  exact ⟨_,hh',by simp;omega⟩

end
end MixedForest
