import MixedForest.Oriented

/-! # Spacing two sets of exterior contacts on a longest cycle -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P C : WalkList n} {f : Fin n → Fin n}

def forward (f : Fin n → Fin n) (A : VSet n) : VSet n :=
  fun y => ∃ x, A x ∧ f x=y

theorem Orbit.arcIn (h : Orbit G S C f) (ha : inside A (verts C)) :
    inside (forward f A) (verts C) := by
  rintro _ ⟨x,hx,rfl⟩
  exact h.step (ha _ hx)

theorem Orbit.arcSize (h : Orbit G S C f) (ha : inside A (verts C)) :
    card (forward f A) = card A := by
  have e : forward f A=verts ((vertices A).map f) := by
    funext x;apply propext
    simp [forward,verts,vertexMem]
  have hh := mappedDistinct (f:=f) (distinctVertices A)
    (fun _ hx _ hy => h.inject (ha _ (vertexMem.mp hx)) (ha _ (vertexMem.mp hy)))
  rw [e,cardList hh,List.length_map];rfl

theorem Orbit.apartShift (h : Orbit G S C f) (ha : inside A (verts C)) (hb : inside B (verts C))
    (he : apart A B) : apart (forward f A) (forward f B) := by
  rintro v ⟨x,hx,rfl⟩ ⟨y,hy,he'⟩
  have hh := h.inject (hb _ hy) (ha _ hx) he'
  subst y;exact he _ hx hy

theorem sizeDisjoint (h : apart A B) :
    card (unionV A B) = card A + card B := partCardSplit h fun _ => Iff.rfl

theorem sizeIntersect (A B : VSet n) :
    card (unionV A B) + card (fun x => A x ∧ B x) = card A+card B := by
  have h₁ := partCardSplit (S:=A) (V:=diffV B A) (U:=unionV A B)
    (fun x hx h => h.2 hx) (by intro x;unfold unionV diffV;grind)
  have h₂ := partCardSplit (S:=fun x => A x ∧ B x) (V:=diffV B A) (U:=B)
    (fun x hx h => h.2 hx.1) (by intro x;unfold diffV;grind)
  omega

theorem Orbit.separated (h : Orbit G S C f)
    (ha : inside A (verts C)) (h₁ : ∀ v, A v → ¬A (f v)) :
    2*card A ≤ C.length := by
  have hap : apart A (forward f A) := by rintro _ h ⟨x,hx,rfl⟩;exact h₁ x hx h
  have hi : inside (unionV A (forward f A)) (verts C) :=
    fun _ u => u.elim (ha _) (h.arcIn ha _)
  have hs := cardMono hi
  rw [sizeDisjoint hap,cardList h.best.1.2.1,h.arcSize ha] at hs;omega

theorem Orbit.spacing (h : Orbit G S C f)
    (ha : inside A (verts C)) (hw : inside W A)
    (h₁ : ∀ v, A v → ¬A (f v)) (h₂ : ∀ v, W v → ¬A (f (f v))) :
    2*card A+card W ≤ C.length ∧
    ((∀ v, W v → ¬A (f (f (f v)))) → 2*(card A+card W) ≤ C.length) := by
  have hi : inside W (verts C) := fun _ h => ha _ (hw _ h)
  let Z := forward f (forward f W)
  have hz : inside Z (verts C) := h.arcIn (h.arcIn hi)
  have hp : apart A Z := by
    rintro _ h ⟨_,⟨x,hx,rfl⟩,rfl⟩;exact h₂ _ hx h
  have hq : apart (forward f A) Z := h.apartShift ha (h.arcIn hi) (by
    rintro _ h ⟨x,hx,rfl⟩;exact h₁ x (hw _ hx) h)
  have hr : apart A (forward f A) := by rintro _ h ⟨x,hx,rfl⟩;exact h₁ x hx h
  have hu : card Z=card W := (h.arcSize (h.arcIn hi)).trans (h.arcSize hi)
  constructor
  · have hd : apart (unionV A (forward f A)) Z := fun _ h hz => h.elim
      (fun h => hp _ h hz) (fun h => hq _ h hz)
    have hs := cardMono (show inside (unionV (unionV A (forward f A)) Z) (verts C)
      from fun _ he => he.elim (fun h' => h'.elim (ha _) (h.arcIn ha _)) (hz _))
    rw [sizeDisjoint hd,sizeDisjoint hr,h.arcSize ha,hu,cardList h.best.1.2.1] at hs
    omega
  intro h₃
  have hw' : apart W (forward f W) := by
    rintro _ h ⟨x,hx,rfl⟩;exact h₁ x (hw _ hx) (hw _ h)
  have hz' : apart Z (forward f Z) := h.apartShift (h.arcIn hi) hz (h.apartShift hi (h.arcIn hi) hw')
  have hu' : inside (unionV A Z) (verts C) := fun _ t => t.elim (ha _) (hz _)
  have ht := h.separated hu' (by
    rintro v (hx|hx) (hy|hy)
    · exact h₁ v hx hy
    · exact hq _ ⟨_,hx,rfl⟩ hy
    · obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hx;exact h₃ _ hu hy
    exact hz' _ hy ⟨_,hx,rfl⟩)
  rw [sizeDisjoint hp,hu] at ht
  exact ht

theorem singletonOn (hx : S x) : pathOn G S [x] := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro v hv;have := List.mem_singleton.mp hv;subst v;exact hx
  intro e he;simp [pathGraph,onEdges,pathEdges] at he

theorem Orbit.banNext (h : Orbit G S C f) (hl : 4≤C.length)
    (hx : S x) (he : x∉C) (ha : into G (verts C) x a) :
    ¬adj G x (f a) :=
  (h.distinct ha.1 (singletonOn hx) (fun _ h h' => he ((List.mem_singleton.mp h) ▸ h'))
    rfl rfl ha.2 hl).1


theorem Orbit.tailLengths (h : Orbit G S C f) (hl : 4≤C.length)
    (hp : pathOn G S P) (ho : apart (verts P) (verts C))
    (hx : P.head? = some x) (hy : P.getLast?=some y) (hle : 2≤P.length) :
    let p := card (into G (verts C) x)+card (into G (verts C) y)
    3*p≤2*C.length ∧ (3≤P.length → 2*p≤C.length) := by
  let A := into G (verts C) x
  let B := into G (verts C) y
  let D := unionV A B
  let E := fun v => A v ∧ B v
  have hx' : x∈P := List.mem_of_head? hx
  have hy' : y∈P := List.mem_of_getLast? hy
  have ha : inside D (verts C) := fun _ h => h.elim (fun h => h.1) (fun h => h.1)
  have hw : inside E D := fun _ h => .inl h.1
  have h₁ (v) (hv : A v) := h.distinct hv.1 hp ho hx hy hv.2 hl
  have h₂ (v) (hv : B v) := h.distinct hv.1 (pathReverse hp)
    (fun _ h => ho _ (List.mem_reverse.mp h)) (List.head?_reverse.trans hy)
    (List.getLast?_reverse.trans hx) hv.2 hl
  have hs : ∀ v, D v → ¬D (f v) := by
    rintro v (h1|h1) (h2|h2)
    · exact h.banNext hl (hp.2.2.1 x hx') (ho _ hx') h1 h2.2
    · exact (h₁ v h1).1 h2.2
    · exact (h₂ v h1).1 h2.2
    exact h.banNext hl (hp.2.2.1 y hy') (ho _ hy') h1 h2.2
  obtain ⟨h3,h4⟩ := h.spacing ha hw hs (by
    rintro v ⟨ha,hb⟩ (h'|h')
    · exact (h₂ v hb).2.1 (by simpa using hle) h'.2
    exact (h₁ v ha).2.1 hle h'.2)
  have hh : card D+card E=card A+card B := sizeIntersect A B
  have hm := cardMono hw
  change 3*(card A+card B)≤2*C.length ∧ (3≤P.length → 2*(card A+card B)≤C.length)
  refine ⟨by omega,fun h => ?_⟩
  rw [←hh]
  apply h4
  rintro v ⟨ha,hb⟩ (h'|h')
  · exact (h₂ v hb).2.2 (by simpa using h) h'.2
  exact (h₁ v ha).2.2 h h'.2

end
end MixedForest
