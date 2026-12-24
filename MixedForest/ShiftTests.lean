import MixedForest.RimAlgebra

/-! # Prescribed spacings for contacts of two distinct exterior vertices -/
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


def jump (f : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0 => id
  | k+1 => fun x => jump f k (f x)

theorem jumpAdd (f : Fin n → Fin n) (k m : Nat) (x : Fin n) :
    jump f (k+m) x=jump f m (jump f k x) := by
  induction k generalizing x with
  | zero => simp [jump]
  | succ k ih => rw [Nat.succ_add,jump,jump];exact ih (f x)

theorem Orbit.jumpIn (h : Orbit G S C f) (hx : x∈C) (k : Nat) : jump f k x∈C := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (h.step hx)

theorem Orbit.jumpInject (h : Orbit G S C f) (hx : x∈C) (hy : y∈C)
    (he : jump f k x=jump f k y) : x=y := by
  induction k generalizing x y with
  | zero => exact he
  | succ k ih => exact h.inject hx hy (ih (h.step hx) (h.step hy) he)

theorem Orbit.jumpCard (h : Orbit G S C f) (ha : inside A (verts C)) (k : Nat) :
    card (forward (jump f k) A)=card A := by
  induction k generalizing A with
  | zero =>
    have he : forward (jump f 0) A=A := by funext v;simp [forward,jump]
    rw [he]
  | succ k ih =>
    have he : forward (jump f (k+1)) A=forward (jump f k) (forward f A) := by
      funext v;apply propext;constructor
      · rintro ⟨u,hh,e⟩;exact ⟨_,⟨u,hh,rfl⟩,e⟩
      · rintro ⟨_,⟨u,hh,rfl⟩,e⟩;exact ⟨_,hh,e⟩
    rw [he,ih (h.arcIn ha),h.arcSize ha]

theorem Orbit.jumpHead {P Q : WalkList n} (h : Orbit G S (P++Q) f)
    (hp : P.head?=some i) (hq : Q.head?=some j) : jump f P.length i=j := by
  induction P generalizing i Q with
  | nil => simp at hp
  | cons x P ih =>
    simp at hp;subst i
    simp only [List.length_cons, jump]
    cases P with
    | nil =>
      cases Q with
      | nil => simp at hq
      | cons u Q => simp at hq;subst j;exact h.fromHead
    | cons a P =>
      rw [show f x=a from h.fromHead]
      exact ih (Q:=Q++[x]) (by simpa using h.spin (L:=[x]) (R₁:=a::P++Q)) rfl
        (by cases Q <;> simp_all only [List.head?_nil,List.head?_cons,List.cons_append,reduceCtorEq])

theorem separateStarts {I J : List Nat}
    (h : cycleOn G (allV n) (P++Q))
    (hx : x∉P++Q) (hy : y∉P++Q) (hne : x≠y)
    (ha : P.head?=some i) (hb : Q.head?=some j) (he : adj G x i) (hu : adj G y j)
    (hl : I.sum=P.length+1) (hr : J.sum=Q.length+1) :
    Packs G (allV n) (I++J) := by
  have hs := linkSplit (openCycle h).1.2.2.2
  obtain ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp h.2.1
  have hp : pathOn G (allV n) P := ⟨by intro h;subst P;simp at ha,h₁,fun _ _ => trivial,hs.1⟩
  have hq : pathOn G (allV n) Q := ⟨by intro h;subst Q;simp at hb,h₂,fun _ _ => trivial,hs.2⟩
  simp only [List.mem_append,not_or] at hx hy
  have ht := pathPrepend hp ha he trivial hx.1
  have hv := pathPrepend hq hb hu trivial hy.2
  apply Packs.mono ((Packs.segment ht.2.2.2 ht.2.1 hl.symm).append
    (Packs.segment hv.2.2.2 hv.2.1 hr.symm) ?_) (fun _ _ => trivial)
  intro z h₄ h₅
  simp [verts] at h₄ h₅
  grind

theorem outsideStarts {I J : List Nat}
    (h : cycleOn G (allV n) (P++Q))
    (hx : x∉P++Q) (hy : y∉P++Q) (hne : x≠y)
    (ha : P.head?=some i) (hb : Q.head?=some j) (he : adj G x i) (hu : adj G y j)
    (hl : I.sum=P.length+3) (hr : J.sum+1=Q.length) :
    Packs G (allV n) (I++J) := by
  cases Q with
  | nil => simp at hb
  | cons u Q =>
    simp at hb;subst u
    rw [show P++j::Q=(P++[j])++Q by simp] at h hx hy
    apply twoFixed h hx hy hne _ (List.getLast?_concat ..) he hu (by simp;omega) (by simpa using hr)
    cases P <;> simp_all only [List.head?_nil,List.head?_cons,List.cons_append,reduceCtorEq]


/-- A distance is unusable when some split of the component list fits around
the two cut points. The split allows the empty prefix. -/
def Unusable (F : List Nat) (k : Nat) : Prop :=
  ∃ I J, F.Perm (I++J) ∧ (I.sum=k+3 ∨ I.sum=k+1 ∨ I.sum+1=k)

theorem Unusable.across (hu : Unusable F P.length)
    (h : cycleOn G (allV n) (P++Q)) (ht : (P++Q).length+2=F.sum)
    (hx : x∉P++Q) (hy : y∉P++Q) (hne : x≠y)
    (ha : P.head?=some i) (hb : Q.head?=some j) (he : adj G x i) (hv : adj G y j) :
    Packs G (allV n) F := by
  obtain ⟨I,J,hF,hi⟩ := hu
  rw [List.length_append,perm_total hF,List.sum_append] at ht
  rcases hi with hi|hi|hi
  · exact (outsideStarts (I:=I) (J:=J) h hx hy hne ha hb he hv hi (by omega)).perm hF.symm
  · exact (separateStarts (I:=I) (J:=J) h hx hy hne ha hb he hv hi (by omega)).perm hF.symm
  · have hs : (Q++P).Perm (P++Q) := List.perm_append_comm
    exact (outsideStarts (I:=J) (J:=I) (rotateRing h) (fun h => hy (hs.mem_iff.mp h))
      (fun h => hx (hs.mem_iff.mp h)) hne.symm hb ha hv he (by omega) hi).perm
        (List.perm_append_comm.trans hF.symm)

theorem Orbit.blocks (h : Orbit G (allV n) C f) (havoid : ¬Packs G (allV n) F)
    (hl : C.length+2=F.sum) (h₀ : 0<k) (hk : k<C.length) (hF : Unusable F k)
    (hx : x∉C) (hy : y∉C) (hne : x≠y) (ha : into G (verts C) x i) :
    ¬adj G y (jump f k i) := by
  intro ht
  obtain ⟨L,hL,hp⟩ := h.top ha.1
  have hm := hp.length_eq
  obtain ⟨P,Q,hq,hk'⟩ := splitAtNumber (P:=i::L) (k:=k) (by omega)
  rw [hq] at hp hL hm
  have hi : P.head?=some i := by cases P <;> simp_all only [List.length_nil,List.nil_append,
    List.head?_cons,List.cons_append,List.cons.injEq] <;> grind
  have hu : Q≠[] := by intro hu;subst Q;simp at hm;omega
  have hq' := List.head?_eq_some_head hu
  rw [←hk',hL.jumpHead hi hq'] at ht
  apply havoid
  exact (hk'.symm ▸ hF : Unusable F P.length).across hL.best.1 (by omega)
    (fun h => hx (hp.mem_iff.mpr h)) (fun h => hy (hp.mem_iff.mpr h)) hne hi hq' ha.2 ht

theorem Orbit.shiftApart (h : Orbit G (allV n) C f) (havoid : ¬Packs G (allV n) F)
    (hl : C.length+2=F.sum) (h₀ : a<d) (hk : d<C.length) (hF : Unusable F (d-a))
    (hx : x∉C) (hy : y∉C) (hne : x≠y) :
    apart (forward (jump f a) (into G (verts C) x))
      (forward (jump f d) (into G (verts C) y)) := by
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,hg⟩
  have h' : jump f (d-a) j=i := by
    rw [show d=d-a+a by omega,jumpAdd] at hg
    exact h.jumpInject (h.jumpIn hj.1 _) hi.1 hg
  exact h.blocks havoid hl (by omega) (by omega) hF hy hx hne.symm hj (by rw [h'];exact hi.2)

end
end MixedForest
