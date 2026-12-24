import MixedForest.RimExile

/-! # Two prescribed shortened blocks on a common cycle -/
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


theorem packWithReserve (hr : rep c R) (he : adj R u v) (hp : F.Perm (2::J))
    (hh : Packs R (free u v) J) : HasRainbowCopy c F := by
  have h₂ := path2 (S:=verts [u,v]) (by simp [verts]) (by simp [verts]) he
  have ha : apart (verts [u,v]) (free u v) := by
    intro i ha hv
    simp only [verts,List.mem_cons,List.not_mem_nil,or_false] at ha
    exact ha.elim hv.1 hv.2
  exact ((Packs.cons h₂ rfl hh ha).perm hp.symm).rainbowCopy hr

theorem ownPath (hp : pathOn G S P) : pathOn G (verts P) P :=
  ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩

theorem pathTakeLeft (hp : pathOn G S (P++Q)) (hn : P≠[]) : pathOn G S P := by
  have ht := pathReverse hp
  rw [List.reverse_append] at ht
  simpa only [List.reverse_reverse] using
    pathReverse (kpRight ht (by simpa))

theorem Orbit.twoShort (h : Orbit G S C f) (ha : i∈C)
    (hx : diffV S (verts C) x) (hy : diffV S (verts C) y) (he : x≠y)
    (h₁ : adj G x i) (h₂ : adj G y (jump f k i)) (hk : 0<k)
    (hl : k<C.length) (hj : J.sum=C.length+1-k) :
    Packs G S ((k+1)::J) := by
  obtain ⟨A,hA,hq⟩ := h.top ha
  have hl' := hq.length_eq
  obtain ⟨P,Q,heq,hP⟩ := splitAtNumber (P:=i::A) (k:=k) (by omega)
  have hi : P.head?=some i := by
    cases P with
    | nil => simp at hP;omega
    | cons j P => simp at heq;rw [heq.1];rfl
  have hQ : Q≠[] := by intro ho;subst Q;simp at heq;subst P;simp at hP hl';omega
  rw [heq] at hA hq
  have ht := (dcOpen hA.best.1).1
  have hv := pathTakeLeft ht (by intro ho;subst P;simp at hi)
  have hw := kpRight ht hQ
  have h₃ : Q.head?=some (jump f k i) := by
    obtain ⟨b,Q',hb⟩ := List.exists_cons_of_ne_nil hQ
    subst Q
    rw [←hP,hA.jumpHead hi (show (b::Q').head?=some b from rfl)]
    rfl
  have hx' : x∉P++Q := fun hm => hx.2 (hq.mem_iff.mpr hm)
  have hy' : y∉P++Q := fun hm => hy.2 (hq.mem_iff.mpr hm)
  simp only [List.mem_append,not_or] at hx' hy'
  have hp := kpJoin (singletonOn hx.1) hv rfl hi h₁ (by
    intro z hz hm;exact hx'.1 ((List.mem_singleton.mp hz) ▸ hm))
  have hp' := kpJoin (singletonOn hy.1) hw rfl h₃ h₂ (by
    intro z hz hm;exact hy'.2 ((List.mem_singleton.mp hz) ▸ hm))
  apply Packs.mono (Packs.cons (ownPath hp) (by simp [hP]) (Packs.cut (ownPath hp') ?_) ?_)
  · exact fun _ hu => hu.elim (hp.2.2.1 _) (hp'.2.2.1 _)
  · have := hq.length_eq
    simp at this ⊢;omega
  intro z hz hz'
  change z∈[x]++P at hz
  change z∈[y]++Q at hz'
  simp only [List.singleton_append,List.mem_cons] at hz hz'
  rcases hz with rfl|hz <;> rcases hz' with rfl|hz'
  · exact he rfl
  · exact hx'.2 hz'
  · exact hy'.1 hz
  exact (List.nodup_append.mp ht.2.1).2.2 _ hz _ hz' rfl

namespace EdgeCycle
variable {s : Nat}
variable (h : EdgeCycle c F q b η w R u v C f x s d p μ E)
include h


theorem separated (hd : d=1) (hF : F.Perm (2::(k+1)::J)) (hk : 0<k)
    (hj : 1<J.sum) (hx : diffV (free u v) (verts C) i)
    (hy : diffV (free u v) (verts C) j) (he : i≠j)
    (ha : into R (verts C) i z) : ¬adj R j (jump f k z) := by
  intro h₁
  have hs := h.dimensions
  have hu := h.orders
  have ht := perm_total hF
  simp only [List.sum_cons] at ht
  exact h.avoid (packWithReserve h.res.full h.res.pair hF
    (h.orbit.twoShort ha.1 hx hy he ha.2 h₁ hk (by omega) (by omega)))
end EdgeCycle


theorem jumpSame (h : ∀ i, A i → A (f (f i))) (hi : A i) (t : Nat) :
    A (jump f (2*t) i) := by
  induction t with
  | zero => exact hi
  | succ t ih =>
    rw [Nat.mul_succ,jumpAdd]; exact h _ ih

theorem Orbit.singleBreak (h : Orbit G S C f) (hg : ∀ i∈C, f (g i)=i)
    (hi : I=forward f A) (hb : B=forward g A)
    (hc : EndsCharge G (verts C) A I B p)
    (hx : card (diffV I B)=1) (hl : C.length=2*p+2)
    (hu : U=unionV I B) (ht : T=diffV (verts C) U) :
    ∀ i, T i → T (f (f i)) := by
  obtain ⟨hs,ha',hs',_⟩ := hc.shell hx hu
  have ha : inside A T := by rw [ht];exact fun i hy => ⟨hc.inA i hy,ha' i hy⟩
  have hp := cardList h.best.1.2.1
  have hT : card T=p+1 := by rw [ht];have := cardSubtract hs;omega
  have hu' : apart U T := by rw [ht];exact cutApart _ _
  have hv : ∀ i, i∈C → U i ∨ T i := by
    rw [ht];exact fun _ h => or_iff_not_imp_left.mpr fun hh => ⟨h,hh⟩
  have ht' : inside T (verts C) := by rw [ht];exact diff_in _ _
  have hz : ∀ j, B j → A (f j) := by
    intro j hj;rw [hb] at hj
    obtain ⟨a,h',rfl⟩ := hj
    rwa [hg _ (hc.inA _ h')]
  have hf : ∀ i, U i → T (f i) := by
    intro i hy
    by_cases hj : B i
    · exact ha _ (hz i hj)
    have hi' := hy
    rw [hu] at hi'
    have hw : I i := Or.resolve_right hi' hj
    apply (hv _ (h.step (hs _ hy))).resolve_left
    intro hu₁
    let V := unionV A U
    have hv' : inside (verts C) V := by
      refine h.round (A:=V) (hs _ hy) (Or.inr hy) ?_
      intro j hj'
      rcases hj' with hj'|hj'
      · right;rw [hu,hi];exact Or.inl ⟨j,hj',rfl⟩
      rw [hu] at hj'
      by_cases h' : B j
      · exact Or.inl (hz j h')
      have he := unitSame (Nat.le_of_eq hx) (show diffV I B j from
          ⟨Or.resolve_right hj' h',h'⟩) (show diffV I B i from ⟨hw,hj⟩)
      exact Or.inr (he.symm ▸ hu₁ : U (f j))
    obtain ⟨j,hj'⟩ := cardPos (show 0<card (diffV T A) by
      have := cardSubtract ha;have := hc.marks;omega)
    exact (hv' j (ht' _ hj'.1)).elim hj'.2 (fun h => hu' j h hj'.1)
  have he := insideEq (show inside (forward f U) T from by
    rintro _ ⟨j,hj,rfl⟩;exact hf j hj)
    (by rw [h.arcSize hs,hs',hT];omega)
  intro i hy
  apply hf
  apply (hv _ (h.step (ht' _ hy))).resolve_right
  intro hh
  rw [←he] at hh
  obtain ⟨j,hj,h'⟩ := hh
  exact hu' i ((h.inject (hs j hj) (ht' _ hy) h') ▸ hj) hy

end
end MixedForest
