import MixedForest.OneLater

/-! # Strict two-end spacing for tails on four or more vertices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {C D P : WalkList n} {f : Fin n → Fin n}

theorem Orbit.round (h : Orbit G S C f) (hx : x∈C) (ha : A x)
    (hf : ∀ v, A v → A (f v)) : inside (verts C) A := by
  obtain ⟨R,hR,he⟩ := h.top hx
  have hh (Q U : WalkList n) (b : Fin n) (hv : Orbit G S (Q++b::U) f)
      (hb : A b) : inside (verts (b::U)) A := by
    induction U generalizing Q b with
    | nil => intro u hu;have : u=b := List.mem_singleton.mp hu;exact this.symm ▸ hb
    | cons a U ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hb
      have ha := hf _ hb;rw [hv.insideStep] at ha
      exact ih (Q++[b]) a (by simpa using hv) ha u hu
  exact fun _ hu => hh [] R x hR ha _ (he.mem_iff.mp hu)

theorem Orbit.opposite (h : Orbit G S C f) (hi : inside A (verts C))
    (hs : ∀ v, A v → ¬A (f v)) (he : C.length ≤ 2*card A) :
    ∀ v, A v → A (f (f v)) := by
  have hap : apart A (forward f A) := by rintro _ hv ⟨v,hv',rfl⟩;exact hs _ hv' hv
  have h₁ : inside (unionV A (forward f A)) (verts C) :=
    fun _ ht => ht.elim (hi _) (h.arcIn hi _)
  intro v hv
  have h₂ : unionV A (forward f A) (f (f v)) := by
    apply Classical.byContradiction;intro hn
    have hc := cardStrict h₁ (h.step (h.step (hi _ hv))) hn
    rw [sizeDisjoint hap,h.arcSize hi,cardList h.best.1.2.1] at hc;omega
  rcases h₂ with hh|⟨x,hx,he⟩
  · exact hh
  have := h.inject (hi _ hx) (h.step (hi _ hv)) he
  subst x;exact (hs v hv hx).elim

theorem Orbit.fourth (h : Orbit G S C f) (ha : a∈C) (hp : pathOn G S P)
    (hd : apart (verts P) (verts C)) (hx : P.head?=some x) (hy : P.getLast?=some y)
    (hm : adj G x a) (hl : 5≤C.length) (ht : 4≤P.length) :
    ¬adj G y (f (f (f (f a)))) := by
  obtain ⟨R,hR,he⟩ := h.top ha
  have hh := he.length_eq
  rcases R with _|⟨u,_|⟨v,_|⟨w,_|⟨z,T⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at hh <;> try omega
  have h₁ : f u = v := hR.insideStep (L:=[a]) (C:=w::z::T)
  have h₂ : f v = w := hR.insideStep (L:=[a,u]) (C:=z::T)
  have h₃ : f w = z := hR.insideStep (L:=[a,u,v]) (C:=T)
  rw [hR.fromHead,h₁,h₂,h₃]
  intro hz
  have := (hR.arc hp (fun _ h k => hd _ h (he.mem_iff.mpr k)) hx hy hm (i:=3) rfl hz).1
  omega

theorem Orbit.strictSpacing (h : Orbit G S C f)
    (ha : inside A (verts C)) (hb : inside B (verts C))
    (hx : 0<card A) (hy : 0<card B)
    (h₁ : ∀ v, unionV A B v → ¬unionV A B (f v))
    (h₂ : ∀ v, A v → ¬B (f (f v))) (h₂' : ∀ v, B v → ¬A (f (f v)))
    (h₃ : ∀ v, A v → B v → ¬unionV A B (f (f (f v))))
    (h₄ : ∀ v, A v → B v → ¬unionV A B (f (f (f (f v))))) :
    2*(card A+card B)<C.length := by
  let D := unionV A B
  let E : VSet n := fun v => A v ∧ B v
  let Z := forward f (forward f E)
  have he : inside E (verts C) := fun _ h' => ha _ h'.1
  have hd : inside D (verts C) := fun _ h' => h'.elim (ha _) (hb _)
  have hz : inside Z (verts C) := h.arcIn (h.arcIn he)
  have hap : apart D Z := by
    rintro _ (hv|hv) ⟨_,⟨v,hv',rfl⟩,rfl⟩
    · exact h₂' _ hv'.2 hv
    exact h₂ _ hv'.1 hv
  have ha' : apart E (forward f E) := by
    rintro _ hv ⟨v,hv',rfl⟩;exact h₁ _ (.inl hv'.1) (.inr hv.2)
  have hz' : apart Z (forward f Z) := h.apartShift (h.arcIn he) hz
    (h.apartShift he (h.arcIn he) ha')
  have hi : inside (unionV D Z) (verts C) := fun _ h' => h'.elim (hd _) (hz _)
  have hs : ∀ v, unionV D Z v → ¬unionV D Z (f v) := by
    rintro v (hv|hv) (ht|ht)
    · exact h₁ _ hv ht
    · obtain ⟨_,⟨u,hu,rfl⟩,heq⟩ := ht
      have := h.inject (h.step (he _ hu)) (hd _ hv) heq
      subst v;exact h₁ _ (.inl hu.1) hv
    · obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hv
      exact h₃ _ hu.1 hu.2 ht
    exact hz' _ ht ⟨_,hv,rfl⟩
  apply Classical.byContradiction;intro hn
  have ht := h.opposite hi hs (by
    rw [sizeDisjoint hap,show card Z=card E from (h.arcSize (h.arcIn he)).trans (h.arcSize he)]
    have hh : card D+card E=card A+card B := sizeIntersect A B
    omega)
  have hu (v) (hv : E v) : False := by
    have hv' : Z (f (f v)) := ⟨_,⟨_,hv,rfl⟩,rfl⟩
    rcases ht _ (.inr hv') with hq|⟨_,⟨u,hu,rfl⟩,heq⟩
    · exact h₄ _ hv.1 hv.2 hq
    have heq' := h.inject (he _ hu) (hz _ hv')
      (h.inject (h.step (he _ hu)) (h.step (hz _ hv')) heq)
    subst u;exact hap _ (.inl hu.1) hv'
  have hu' (v) (hv : A v) : A (f (f v)) := by
    rcases ht _ (.inl (.inl hv)) with (hv'|hv')|⟨_,⟨z,hz,rfl⟩,_⟩
    · exact hv'
    · exact (h₂ v hv hv').elim
    exact (hu _ hz).elim
  obtain ⟨x,hx⟩ := cardPos hx
  obtain ⟨y,hy⟩ := cardPos hy
  have hi' := h.round (A:=unionV A (forward f A)) (ha _ hx) (.inl hx) (by
    rintro v (hv|⟨w,hw,rfl⟩)
    · exact .inr ⟨_,hv,rfl⟩
    exact .inl (hu' _ hw))
  rcases hi' _ (hb _ hy) with h|⟨v,hv,rfl⟩
  · exact hu _ ⟨h,hy⟩
  exact h₁ _ (.inl hv) (.inr hy)

theorem Orbit.strictTail (h : Orbit G S C f) (hl : 5≤C.length)
    (hp : pathOn G S P) (ho : apart (verts P) (verts C))
    (hx : P.head? = some x) (hy : P.getLast?=some y) (hle : 4≤P.length)
    (hne : 0<card (into G (verts C) x)) (hne' : 0<card (into G (verts C) y)) :
    let p := card (into G (verts C) x)+card (into G (verts C) y)
    2*p<C.length := by
  let A := into G (verts C) x
  let B := into G (verts C) y
  let D := unionV A B
  have hx' : x∈P := List.mem_of_head? hx
  have hy' : y∈P := List.mem_of_getLast? hy
  have ha : inside D (verts C) := fun _ h => h.elim (fun h => h.1) (fun h => h.1)
  have h₁ (v) (hv : A v) := h.distinct hv.1 hp ho hx hy hv.2 (by omega)
  have h₂ (v) (hv : B v) := h.distinct hv.1 (pathReverse hp)
    (fun _ h => ho _ (List.mem_reverse.mp h)) (List.head?_reverse.trans hy)
    (List.getLast?_reverse.trans hx) hv.2 (by omega)
  have hs : ∀ v, D v → ¬D (f v) := by
    rintro v (h1|h1) (h2|h2)
    · exact h.banNext (by omega) (hp.2.2.1 x hx') (ho _ hx') h1 h2.2
    · exact (h₁ v h1).1 h2.2
    · exact (h₂ v h1).1 h2.2
    exact h.banNext (by omega) (hp.2.2.1 y hy') (ho _ hy') h1 h2.2
  refine h.strictSpacing (A:=A) (B:=B) (fun _ h => h.1) (fun _ h => h.1) hne hne' hs ?_ ?_ ?_ ?_
  · exact fun _ hv ht => (h₁ _ hv).2.1 (by omega) ht.2
  · exact fun _ hv ht => (h₂ _ hv).2.1 (by simp;omega) ht.2
  · rintro v hu hv (ht|ht)
    · exact (h₂ _ hv).2.2 (by simp;omega) ht.2
    exact (h₁ _ hu).2.2 (by omega) ht.2
  rintro v hu hv (ht|ht)
  · exact h.fourth hv.1 (pathReverse hp)
      (fun _ h => ho _ (List.mem_reverse.mp h)) (List.head?_reverse.trans hy)
      (List.getLast?_reverse.trans hx) hv.2 hl (by simpa) ht.2
  exact h.fourth hu.1 hp ho hx hy hu.2 hl hle ht.2

theorem Orbit.outsideAtEquality (h : Orbit G (allV n) C f)
    {N d : Nat} (hc : connected G (allV n)) (hd : ∀ x, d≤deg G x)
    (hm : 2*d≤C.length) (hn : N=2*d+m+2) (hb : 2*m≤d)
    (hh : m+3≤d) (h7 : m+7≤2*d) (hno : ¬hasPath G (allV n) N) :
    noCross G (outside (verts C)) (outside (verts C)) := by
  apply Classical.byContradiction;intro he
  obtain ⟨x,y,l,hl,hx,hp,hmax⟩ := rootLongest hc
    (by rw [cardList h.best.1.2.1];omega) he
  have hlen : C.length+l<N := by
    obtain ⟨P,hP,hq⟩ := cycleAppend h.best.1 hx hp
    exact Nat.lt_of_not_ge fun h => hno (pathLengthDown hP (by omega) (by omega))
  have dy := hp.degree (hmax x hx)
  have ey := upperDegreeSplit G (S:=verts C) hp.mem
  have hy := hd y
  have hy' : hasRoot G (verts C) y := cardPos (S:=into G (verts C) y) (by omega)
  have dx := hp.flip.degree (hmax y hy')
  have ex := upperDegreeSplit G (S:=verts C) hp.flip.mem
  have hx' := hd x
  obtain ⟨P,hP,hu,hv,rfl⟩ := hp
  obtain ⟨h₁,h₂⟩ := h.tailLengths (by omega) (pathWiden hP (fun _ _ => trivial)) hP.2.2.1 hu hv hl
  by_cases hlen' : 4≤P.length
  · have := h.strictTail (by omega) (pathWiden hP (fun _ _ => trivial))
      hP.2.2.1 hu hv hlen' (by omega) (by omega)
    omega
  by_cases hh : 3≤P.length
  · have := h₂ hh;omega
  omega

end
end MixedForest
