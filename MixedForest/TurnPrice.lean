import MixedForest.ThirdSparse

/-! # Charging the vertices displaced by a second witness -/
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


theorem Orbit.turnPrice (h : Orbit G (allV n) C f) (hp : Peak G (allV n) C x)
    (hm : ∀ Q y, longestCycle G (allV n) Q → Peak G (allV n) Q y →
        countIn G (verts C)≤countIn G (verts Q))
    (hy : y∉C) (hne : x≠y)
    (hi : i∈C) (hl : ¬adj G x (f i))
    (ha : adj G y i) (hb : adj G y (f (f i))) :
    card (into G (verts C) (f i))≤card (into G (verts C) y) := by
  obtain ⟨P,hP,_,hv⟩ := h.displace hi trivial hy ha hb
  have h₀ : x∉P := by
    change ¬verts P x
    rw [hv]
    exact fun hx => hx.elim hne (fun hx => hp.2.1 hx.1)
  have h₁ : inside (into G (verts C) x) (into G (verts P) x) := by
    intro a hh
    rw [hv]
    exact ⟨.inr ⟨hh.1,fun he => hl (he ▸ hh.2)⟩,hh.2⟩
  have h₂ : Peak G (allV n) P x :=
    ⟨trivial,h₀,fun Q hQ z hz ho => Nat.le_trans (hp.2.2 Q hQ z hz ho) (cardMono h₁)⟩
  have h₃ := hm P x hP h₂
  have hx : verts P y := by rw [hv];exact .inl rfl
  have he : without (verts P) y=without (verts C) (f i) := by
    rw [hv];funext a;apply propext
    change ((a=y ∨ (a∈C ∧ a≠f i)) ∧ a≠y) ↔ _
    simp [without,verts];grind
  have h₄ : inside (into G (verts P) y) (into G (verts C) y) := by
    intro a hh
    have := hh.1
    rw [hv] at this
    exact ⟨(this.resolve_left (adjNe hh.2).symm).1,hh.2⟩
  rw [eraseCount G (verts C) (f i),eraseCount G (verts P) y,he,
    ←intoEq G hx,←intoEq G (show verts C (f i) from h.step hi)] at h₃
  have := cardMono h₄
  omega

theorem peakEquality (hi : inside A S) (hj : inside B S)
    (ha : apart A B) (he : card A+card B=card S) :
    ∀ a, S a → A a ∨ B a := by
  have hu : inside (unionV A B) S := fun _ hx => hx.elim (hi _) (hj _)
  have hv := sizeDisjoint ha
  have hs := cardSubtract hu
  intro a hx
  apply Classical.byContradiction
  intro h
  have hh : diffV S (unionV A B) a := ⟨hx,h⟩
  have := removeOneCard hh
  omega

theorem Orbit.smallOffMark (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hl : 4≤C.length) (he : C.length=2*card (into G (verts C) x))
    (hy : S y) (hy' : y∉C) (hd : 2≤card (into G (verts C) y)) :
    inside (into G (verts C) y) (into G (verts C) x) := by
  let A := into G (verts C) x
  have ha : inside A (verts C) := fun _ hi => hi.1
  have hb : inside (forward f A) (verts C) := by rintro _ ⟨i,hi,rfl⟩;exact h.step hi.1
  have h₁ : apart A (forward f A) := by
    rintro _ ha ⟨i,hi,rfl⟩
    exact h.banNext hl hx ho hi ha.2
  have h₂ : card (forward f A)=card A := h.jumpCard ha 1
  have hu := peakEquality ha hb h₁ (by rw [h₂,cardList h.best.1.2.1,he];unfold A;omega)
  rintro j ⟨hj,hj'⟩
  rcases hu j hj with ha|⟨i,hi,rfl⟩
  · exact ha
  have := h.touchCost hx ho hy hy' hl hi hj'
  omega

theorem Orbit.noPartner (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hl : 4≤C.length) (he : C.length=2*card (into G (verts C) x))
    (hy : S y) (hy' : y∉C) (hd : hasRoot G (verts C) y) :
    ¬adj G x y := by
  intro he'
  obtain ⟨a,ha,hya⟩ := hd
  obtain ⟨Q,g,hg₁,hg₂,_,hg⟩ := h.back
  have h₀ := h.step ha
  have hprev : ∀ i∈C, g i∈C := by
    intro i hi
    exact hg₂.mem_iff.mpr (hg₁.step (hg₂.mem_iff.mp hi))
  have h₁ := hprev a ha
  have h₂ := hprev _ h₁
  have hs := h.coverAt (A:=into G (verts C) x) (fun _ hi => hi.1)
    (fun _ hi hh => h.banNext hl hx ho hi hh.2) (Nat.le_of_eq he) h₂
  have hp := path2 hx hy he'
  have hdis : apart (verts [x,y]) (verts C) := by
    intro a hi; simp [verts] at hi;rcases hi with rfl|rfl <;> assumption
  rcases hs with hh|hh
  · have hh' := (h.distinct hh.1 hp hdis rfl rfl hh.2 hl).2.1 (by simp)
    rw [hg _ h₁,hg _ ha] at hh'
    exact hh' hya
  have hh' := (h.distinct hh.1 hp hdis rfl rfl hh.2 hl).1
  rw [hg _ h₁,hg _ ha] at hh'
  exact hh' hya


theorem Orbit.tiedFlanks (h : Orbit G (allV n) C f) (hp : Peak G (allV n) C x)
    (hm : ∀ Q y, longestCycle G (allV n) Q → Peak G (allV n) Q y →
        countIn G (verts C)≤countIn G (verts Q))
    (hy : y∉C) (hne : x≠y) (hl : 4≤C.length)
    (ha : A=into G (verts C) x) (hb : B=into G (verts C) y) (hi : inside B A)
    (he : C.length=2*card A) :
    ∃ U, inside U (forward f A) ∧ 2*card B≤card A+card U ∧
      ∀ v, U v → card (into G (verts C) v)≤card B := by
  subst A B
  let A := into G (verts C) x
  let B := into G (verts C) y
  have h₁ : inside B (verts C) := fun _ hi => hi.1
  have hl₁ : inside A (verts C) := fun _ hi => hi.1
  have hs : ∀ v, A v → ¬A (f v) := fun v hv hh =>
    h.banNext hl hp.1 hp.2.1 hv hh.2
  have hl₂ : inside (forward f B) (forward f A) := by
    rintro _ ⟨i,hi',rfl⟩; exact ⟨i,hi _ hi',rfl⟩
  obtain ⟨Q,g,hg,hr,_,hu⟩ := h.back
  have hv : ∀ i, B i → g i∈C := fun i hi =>
    hr.mem_iff.mpr (hg.step (hr.mem_iff.mp hi.1))
  have hl₃ : inside (forward g B) (forward f A) := by
    rintro _ ⟨i,hi',rfl⟩
    have hg' : g (g i)∈C := hr.mem_iff.mpr (hg.step (hr.mem_iff.mp (hv i hi')))
    rcases h.coverAt hl₁ hs (Nat.le_of_eq he) hg' with hv'|hj
    · exact ⟨_,hv',hu _ (hv i hi')⟩
    rw [hu _ (hv i hi')] at hj
    have h' := hs _ hj
    rw [hu _ hi'.1] at h'
    exact (h' (hi _ hi')).elim
  have h₂ : card (forward f A)=card A := h.jumpCard hl₁ 1
  have h₃ : card (forward f B)=card B := h.jumpCard h₁ 1
  have h₄ : card (forward g B)=card B :=
    hg.jumpCard (fun i hi => hr.mem_iff.mp (h₁ i hi)) 1
  refine ⟨fun i => forward f B i ∧ forward g B i,fun i hu => hl₂ i hu.1,?_,?_⟩
  · have hh := sizeIntersect (forward f B) (forward g B)
    have := cardMono (show inside (unionV (forward f B) (forward g B)) (forward f A) from
      fun _ hh => hh.elim (hl₂ _) (hl₃ _))
    change 2*card B≤card A+card (fun i => forward f B i ∧ forward g B i)
    omega
  rintro _ ⟨⟨i,hi',rfl⟩,j,hj,hj'⟩
  have h₅ : f (f i)=j := by rw [←hj',hu j hj.1]
  exact h.turnPrice hp hm hy hne hi'.1 (h.banNext hl hp.1 hp.2.1 (hi i hi'))
    hi'.2 (by rw [h₅];exact hj.2)

end
end MixedForest
