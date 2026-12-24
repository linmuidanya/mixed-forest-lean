import MixedForest.AlternatingPair

/-! # Two prescribed even arcs with a genuine two-vertex prefix -/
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


theorem cutAfterHead (hp : pathOn G (allV n) C) (ha : C.head?=some i)
    (hk : 0<k) (hl : k<C.length) :
    ∃ P Q j, C=P++Q ∧ P.length=k ∧ P.head?=some i ∧ Q.head?=some j ∧
       pathOn G (allV n) P ∧ pathOn G (allV n) Q := by
  obtain ⟨P,Q,rfl,h₀⟩ := splitAtNumber (Nat.le_of_lt hl)
  have h₁ : P≠[] := by intro h;subst P;simp at h₀;omega
  have h₂ : Q≠[] := by intro h;subst Q;simp at hl;omega
  obtain ⟨h₃,h₄,_⟩ := List.nodup_append.mp hp.2.1
  obtain ⟨h₅,h₆⟩ := linkSplit hp.2.2.2
  exact ⟨P,Q,Q.head h₂,rfl,h₀,by cases P <;> simp_all only [List.head?_cons,List.cons_append,
    ne_eq,not_true_eq_false],
    List.head?_eq_some_head h₂,⟨h₁,h₃,fun _ _ => trivial,h₅⟩,⟨h₂,h₄,fun _ _ => trivial,h₆⟩⟩

theorem headMember (h : P.head?=some i) : i∈P := by
  cases P with
  | nil => simp at h
  | cons a P => simp at h;exact List.mem_cons.mpr (Or.inl h.symm)

theorem Orbit.evenJump (h : Orbit G S C f) (hi : inside A (verts C))
    (hs : ∀ i, A i → ¬A (f i)) (he : C.length≤2*card A)
    (hk : k%2=0) (ha : A i) : A (jump f k i) := by
  have hv := h.opposite hi hs he
  have hq : ∀ a i, A i → A (jump f (2*a) i) := by
    intro a;induction a with
    | zero => exact fun _ h => h
    | succ a ih =>
      intro j hj
      rw [Nat.mul_succ,show 2*a+2=2+2*a by omega,jumpAdd]
      exact ih _ (hv _ hj)
  rw [show k=2*(k/2) by omega];exact hq _ _ ha

theorem prefixSegments (hp : pathOn G (allV n) P) (hq : pathOn G (allV n) Q)
    (hd : apart (verts P) (verts Q)) (hx : x∉P++Q) (hy : y∉P++Q) (hz : z∉P++Q)
    (h₁ : x≠y) (h₂ : x≠z) (he : adj G y z) (hi : P.head?=some i) (hj : Q.head?=some j)
    (ha : adj G y i) (hb : adj G x j) :
    Packs G (allV n) [P.length+2,Q.length+1] := by
  simp only [List.mem_append,not_or] at hx hy hz
  have hP := pathPrepend hp hi ha trivial hy.1
  have hP' := pathPrepend hP rfl (adjSym he) trivial (by simp [hz.1,Ne.symm (adjNe he)])
  have hQ := pathPrepend hq hj hb trivial hx.2
  exact pairOfPaths hP' hQ (by
    intro a hu hv
    simp [verts] at hu hv
    change ∀ a, a∈P → a∈Q → False at hd
    grind)

theorem alignedSegments (ho : Orbit G (allV n) C f) (hp : pathOn H (allV n) C)
    (hx : x∉C) (hy : y∉C) (hz : z∉C)
    (h₁ : x≠y) (h₂ : x≠z) (he : adj H y z)
    (hl : C.length=k+m) (hk : 0<k) (hm : 0<m)
    (hi : C.head?=some i) (ha : adj H y i) (hb : adj H x (jump f k i)) :
    Packs H (allV n) [k+2,m+1] := by
  obtain ⟨P,Q,j,Hc,Hl,Hh,Hj,Hp,Hq⟩ := cutAfterHead hp hi hk (by omega)
  subst C
  rw [←Hl,ho.jumpHead Hh Hj] at hb
  have hf := prefixSegments Hp Hq (splitDifferent hp.2.1) hx hy hz h₁ h₂ he Hh Hj ha hb
  rw [List.length_append] at hl
  rwa [Hl,show Q.length=m by omega] at hf


theorem exceptOne (hi : inside B A) (h : card A≤card B+1) (ha : A i) (hb : A j)
    (he : i≠j) : B i ∨ B j := by
  by_cases h₁ : B i
  · exact .inl h₁
  by_cases h₂ : B j
  · exact .inr h₂
  have hm : inside (verts [i,j]) (diffV A B) := by intro v hv;simp [verts] at hv;grind [diffV]
  have := cardMono hm
  rw [cardList (by simp [he])] at this
  have := cardSubtract hi
  simp only [List.length_cons,List.length_nil] at *
  omega

theorem blockedAlignment (ho : Orbit G (allV n) C f) (hp : pathOn H (allV n) C)
    (hx : x∉C) (hy : y∉C) (hz : z∉C)
    (h₁ : x≠y) (h₂ : x≠z) (he : adj H y z)
    (hl : C.length=k+m) (hk : 0<k) (hm : 0<m) (hk' : k%2=0) (hm' : m%2=0)
    (hi : C.head?=some i) (ha : into G (verts C) x i)
    (hc : C.length=2*card (into G (verts C) x))
    (hd : inside (into G (verts C) y) (into G (verts C) x))
    (hf : card (into G (verts C) x) ≤ card (into G (verts C) y)+1)
    (hs : ∀ j, adj G x j → adj H x j) (ht : ∀ j, adj G y j → adj H y j) :
    Packs H (allV n) [k+2,m+1] := by
  have hn : 4≤C.length := by omega
  have hj (a : Nat) (hv : a%2=0) : into G (verts C) x (jump f a i) :=
    ho.evenJump (fun _ hu => hu.1) (fun _ hu hv => ho.banNext hn trivial hx hu hv.2)
      (Nat.le_of_eq hc) hv ha
  by_cases hh : adj G y i
  · exact alignedSegments ho hp hx hy hz h₁ h₂ he hl hk hm hi (ht _ hh) (hs _ (hj k hk').2)
  obtain ⟨P,Q,j,Hc,Hl,Hh,Hj,Hp,Hq⟩ := cutAfterHead hp hi hm (by omega)
  subst C
  have hv := hj m hm'
  rw [←Hl,ho.jumpHead Hh Hj] at hv
  have h₃ := splitDifferent hp.2.1
  have h₄ : i≠j := fun hn => h₃ _ (headMember Hh) (hn.symm ▸ headMember Hj)
  have h₅ := exceptOne hd hf ha hv h₄
  have hy' := (h₅.resolve_left (fun hu => hh hu.2)).2
  have hv' := prefixSegments Hq Hp (fun a hq hp => h₃ a hp hq)
    (by simpa only [List.mem_append,or_comm] using hx)
    (by simpa only [List.mem_append,or_comm] using hy)
    (by simpa only [List.mem_append,or_comm] using hz)
    h₁ h₂ he Hj Hh (ht _ hy') (hs _ ha.2)
  rw [List.length_append] at hl
  rwa [Hl,show Q.length=k by omega] at hv'

end
end MixedForest
