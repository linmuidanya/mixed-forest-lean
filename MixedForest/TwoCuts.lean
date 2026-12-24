import MixedForest.OutsideRoot

/-! # The two cuts at distinct neighbors of one exterior vertex -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q C : WalkList n} {f : Fin n → Fin n}

structure TwoCuts (G : Graph n) (S : VSet n) (C : WalkList n)
    (x u v : Fin n) (P Q : WalkList n) : Prop where
  lp : pathOn G S P
  rp : pathOn G S Q
  left : P.head?=some u
  right : Q.head?=some v
  lastL : ∃ b, P.getLast?=some b ∧ adj G x b
  lastR : ∃ a, Q.getLast?=some a ∧ adj G x a
  perm : C.Perm (P++Q)

theorem Orbit.arcHead (h : Orbit G S C f) (ha : a∈C) :
    ∃ P, Orbit G S (P++[a]) f ∧ C.Perm (P++[a]) ∧
      P.head?=some (f a) := by
  obtain ⟨Q,hQ,hp⟩ := h.top ha
  cases Q with
  | nil => have := hQ.best.1.1;simp at this
  | cons u R =>
    exact ⟨_,hQ.spin (L:=[a]) (R₁:=u::R),hp.trans (List.perm_append_comm (l₁:=[a]) (l₂:=u::R)),by rw [hQ.fromHead];rfl⟩

theorem Orbit.cuts (h : Orbit G S C f) (ha : into G (verts C) x a)
    (hb : into G (verts C) x b) (hn : a≠b) :
    ∃ P Q, TwoCuts G S C x (f a) (f b) P Q ∧ Orbit G S (P++Q) f := by
  obtain ⟨D,hD,hp,hh⟩ := h.arcHead ha.1
  have hmb : b∈D := (List.mem_append.mp (hp.mem_iff.mp hb.1)).resolve_right
    (by simpa using hn.symm)
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp hmb
  let P := L++[b]
  let Q := R++[a]
  have he : (L++b::R)++[a]=P++Q := by simp [P,Q]
  rw [he] at hD hp
  have hq : Q ≠ [] := by simp [Q]
  have hq₀ : P ≠ [] := by simp [P]
  have hl : P.head?=some (f a) := by simpa [P,List.head?_append] using hh
  have hr : Q.head?=some (f b) := by
    cases R with
    | nil =>
      have h₁ : Orbit G S (L++b::a::[]) f := by simpa [Q,P] using hD
      have hh := h₁.insideStep (L:=L)
      simpa [Q] using hh.symm
    | cons y T =>
      have h₁ : Orbit G S (L++b::y::(T++[a])) f := by simpa [Q,P] using hD
      have hh := h₁.insideStep (L:=L)
      simpa [Q] using hh.symm
  exact ⟨P,Q,⟨vinePrefix (dcOpen hD.best.1).1 hq₀,kpRight (dcOpen hD.best.1).1 hq,
    hl,hr,⟨b,by simp [P],hb.2⟩,⟨a,by simp [Q],ha.2⟩,hp⟩,hD⟩

theorem TwoCuts.separate (h : TwoCuts G S C x u v P Q) (hc : C.Nodup) :
    apart (verts P) (verts Q) := by
  intro z hz hz'
  exact (List.nodup_append.mp (h.perm.nodup hc)).2.2 z hz z hz' rfl

theorem TwoCuts.join (h : TwoCuts G S C x u v P Q) (hc : C.Nodup) (hs : S x) (ho : x∉C) :
    pathOn G S ((P++[x])++Q.reverse) := by
  obtain ⟨b,hb,he⟩ := h.lastL
  obtain ⟨a,ha,hf⟩ := h.lastR
  have hm : x∉P++Q := fun hp => ho (h.perm.mem_iff.mpr hp)
  simp only [List.mem_append,not_or] at hm
  have hl := pathSnoc h.lp hb (adjSym he) hs hm.1
  apply kpJoin hl (pathReverse h.rp) (by simp) (List.head?_reverse.trans ha) hf
  intro z hz hz'
  rcases List.mem_append.mp hz with hz|hz
  · exact h.separate hc _ hz (List.mem_reverse.mp hz')
  have := List.mem_singleton.mp hz;subst z;exact hm.2 (List.mem_reverse.mp hz')

theorem Orbit.noSuccessor (h : Orbit G S C f) (hx : S x) (ho : x∉C) :
    noCross G (forward f (into G (verts C) x)) (forward f (into G (verts C) x)) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ he
  have hn : a≠b := fun h => adjNe he (by rw [h])
  obtain ⟨P,Q,hs,_⟩ := h.cuts ha hb hn
  have hj := hs.join h.best.1.2.1 hx ho
  have hl := hs.perm.length_eq
  have h3 := h.best.1.1
  simp only [List.length_append] at hl
  have hc := kpClose hj (u:=f a) (v:=f b)
    (by simp [List.head?_append,hs.left])
    (by rw [List.getLast?_append,List.getLast?_reverse,hs.right];rfl) (adjSym he) (by simp;omega)
  have := h.best.2 _ hc;simp only [List.length_append,List.length_reverse,List.length_singleton] at this;omega


theorem TwoCuts.through (h : TwoCuts G S C x u v P Q) (hc : longestCycle G S C)
    (hx : S x) (ho : x∉C) (hy : S y) (he : y∉C) (hne : x≠y) (hyu : adj G y u)
    {R : WalkList n} {w : Fin n} (hr : pathOn G S R)
    (hp : inside (verts R) (verts Q)) (hlen : Q.length≤R.length+1)
    (hh : R.head?=some w) (hl : R.getLast?=Q.getLast?) :
    ¬adj G y w := by
  intro hyw
  obtain ⟨b,hb,ha⟩ := h.lastL
  obtain ⟨a,ha',hb'⟩ := h.lastR
  have hm : x∉P++Q := fun hp => ho (h.perm.mem_iff.mpr hp)
  have hm' : y∉P++Q := fun hp => he (h.perm.mem_iff.mpr hp)
  simp only [List.mem_append,not_or] at hm hm'
  have hleft := pathSnoc h.lp hb (adjSym ha) hx hm.1
  have hj := kpJoin hleft (pathReverse hr) (by simp) (List.head?_reverse.trans (hl.trans ha')) hb' (by
    intro z hz hz'
    rcases List.mem_append.mp hz with hz|hz
    · exact h.separate hc.1.2.1 _ hz (hp _ (List.mem_reverse.mp hz'))
    have := List.mem_singleton.mp hz;subst z;exact hm.2 (hp _ (List.mem_reverse.mp hz')))
  have hh' : y∉(P++[x])++R.reverse := by
    intro h
    rcases List.mem_append.mp h with h|h
    · exact (List.mem_append.mp h).elim hm'.1 (fun h => hne (List.mem_singleton.mp h).symm)
    exact hm'.2 (hp y (List.mem_reverse.mp h))
  have hk := pathSnoc hj (by rw [List.getLast?_append,List.getLast?_reverse,hh];rfl) (adjSym hyw) hy hh'
  have h₁ := h.perm.length_eq
  rw [List.length_append] at h₁
  have h₂ := hc.1.1
  have h₃ := hc.2 _ (kpClose hk (u:=u) (by simp [List.head?_append,h.left])
    (by rw [List.getLast?_concat]) hyu (by simp;omega))
  simp only [List.length_append,List.length_reverse,List.length_singleton] at h₃
  omega

theorem Orbit.otherSuccessor (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hy : S y) (he : y∉C) (hne : x≠y) (ha : into G (verts C) x a)
    (hya : adj G y (f a)) (hl : 4≤C.length) (hb : into G (verts C) x b)
    (hn : a≠b) : ¬adj G y (f b) ∧ ¬adj G y (f (f b)) := by
  obtain ⟨P,Q,hc,hq⟩ := h.cuts ha hb hn
  have h₀ := hc.through h.best hx ho hy he hne hya hc.rp (fun _ h => h)
    (Nat.le_succ _) hc.right rfl
  refine ⟨h₀,?_⟩
  have hv := hc.right
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hv
  have hn : Q ≠ [] := by
    intro hv;subst Q
    obtain ⟨a',ha',hg⟩ := hc.lastR
    have : f b=a' := Option.some.inj ha'
    exact h.banNext hl hx ho hb (this.symm ▸ hg)
  obtain ⟨v,Q,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hh : f (f b)=v := hq.insideStep
  rw [hh]
  exact hc.through h.best hx ho hy he hne hya
    (kpRight (A:=[f b]) (B:=v::Q) hc.rp (by simp))
    (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _) rfl
    (List.getLast?_cons_of_ne_nil (by simp : v::Q≠[])).symm


theorem Orbit.touchCost (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hy : S y) (he : y∉C) (hl : 4≤C.length) (ha : into G (verts C) x a)
    (hya : adj G y (f a)) :
    2*card (into G (verts C) x) + card (into G (verts C) y) ≤ C.length+1 := by
  have hne : x≠y := fun e => h.banNext hl hx ho ha (e.symm ▸ hya)
  let D := into G (verts C) x
  let I := forward f D
  let J := forward f I
  let Y := into G (verts C) y
  have hi : inside D (verts C) := fun _ h => h.1
  have hi' : inside I (verts C) := h.arcIn hi
  have hj' : inside J (verts C) := h.arcIn hi'
  have hap : apart D I := by
    rintro _ ht ⟨b,hb,rfl⟩;exact h.banNext hl hx ho hb ht.2
  have hq : apart I J := h.apartShift hi hi' hap
  have hv : I (f a) := ⟨a,ha,rfl⟩
  have hd₁ : apart (without I (f a)) J := fun _ h => hq _ h.1
  have hd₂ : apart (unionV (without I (f a)) J) Y := by
    rintro v (⟨⟨b,hb,rfl⟩,hn⟩|⟨_,⟨b,hb,rfl⟩,rfl⟩) hv
    · exact (h.otherSuccessor hx ho hy he hne ha hya hl hb (fun h => hn (by rw [h]))).1 hv.2
    by_cases ht : a=b
    · subst b
      exact h.banNext hl hy he (a:=f a) ⟨hi' _ ⟨a,ha,rfl⟩,hya⟩ hv.2
    exact (h.otherSuccessor hx ho hy he hne ha hya hl hb ht).2 hv.2
  have hm := cardMono (show inside (unionV (unionV (without I (f a)) J) Y) (verts C) from
    fun _ h => h.elim (fun h => h.elim (fun h => hi' _ h.1) (hj' _)) (fun h => h.1))
  rw [sizeDisjoint hd₂,sizeDisjoint hd₁,cardList h.best.1.2.1] at hm
  have hI : card I=card D := h.arcSize hi
  have hJ : card J=card I := h.arcSize hi'
  have := removeOneCard hv
  change 2*card D+card Y≤C.length+1
  omega

end
end MixedForest
