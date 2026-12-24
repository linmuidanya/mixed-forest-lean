import MixedForest.SlotOrder

/-! # Turning a slot matching into vertex-disjoint paths -/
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


def weave (g : Fin n → Fin n) : WalkList n → WalkList n
  | [] => []
  | i::P => i::g i::weave g P

theorem weaveLength (g : Fin n → Fin n) (P : WalkList n) :
    (weave g P).length=2*P.length := by
  induction P with
  | nil => rfl
  | cons i P ih => simp only [weave,List.length_cons,ih];omega

theorem weaveMem (h : x∈weave g P) : x∈P ∨ ∃ i∈P, g i=x := by
  induction P with
  | nil => simp [weave] at h
  | cons i P ih =>
    rcases List.mem_cons.mp h with h|h
    · exact .inl (List.mem_cons.mpr (Or.inl h))
    rcases List.mem_cons.mp h with h|h
    · exact .inr ⟨i,by simp,h.symm⟩
    rcases ih h with h|⟨j,h,he⟩
    · exact .inl (by simp [h])
    exact .inr ⟨j,by simp [h],he⟩

theorem weaveHead (g : Fin n → Fin n) (P : WalkList n) :
    (weave g P).head?=P.head? := by cases P <;> rfl

namespace Slotting
variable (hs : Slotting G A B I f g) (hi : inside A I) (ha : apart A B)
include hs hi

theorem support (hp : inside (verts P) A) : inside (verts (weave g P)) (unionV A B) := by
  intro i h'
  rcases weaveMem h' with h|⟨j,h,rfl⟩
  · exact .inl (hp _ h)
  exact .inr (hs.2 j (hi _ (hp _ h))).1

include ha

theorem apartRow (hp : inside (verts P) A) (hz : I z) (ho : z∉P) :
    g z∉weave g P := by
  intro h'
  rcases weaveMem h' with h|⟨j,h,he⟩
  · exact ha _ (hp _ h) (hs.2 _ hz).1
  exact ho (hs.1 j z (hi _ (hp _ h)) hz he ▸ h)

theorem apartHub (hp : inside (verts P) A) (hz : A z) (ho : z∉P) :
    z∉weave g P := by
  intro h'
  rcases weaveMem h' with h|⟨j,h,rfl⟩
  · exact ho h
  exact ha _ hz (hs.2 _ (hi _ (hp _ h))).1

theorem separate (hp : inside (verts P) A) (hq : inside (verts Q) A)
    (hd : apart (verts P) (verts Q)) : apart (verts (weave g P)) (verts (weave g Q)) := by
  intro i h'
  rcases weaveMem h' with h|⟨j,h,rfl⟩
  · exact hs.apartHub hi ha hq (hp _ h) (hd _ h)
  exact hs.apartRow hi ha hq (hi _ (hp _ h)) (hd _ h)

theorem realize (hp : inside (verts P) A) (hf : Following f P)
    (hn : P.Nodup) (he : P≠[]) : pathOn G (unionV A B) (weave g P) := by
  induction P with
  | nil => contradiction
  | cons i P ih =>
    have hx : A i := hp _ (by simp [verts])
    have hx' := hi _ hx
    have h₀ := hs.2 _ hx'
    have h₁ := h₀.2.1 hx
    have hq : inside (verts P) A := fun j hj => hp _ (List.mem_cons.mpr (.inr hj))
    obtain ⟨ho,hn'⟩ := List.nodup_cons.mp hn
    cases P with
    | nil => exact path2 (.inl hx) (.inr h₀.1) h₁
    | cons j Q =>
      have hh := ih hq hf.drop hn' (by simp)
      have hv : A (f i) := by rw [hf.first];exact hq _ (by simp [verts])
      have hu := adjSym (h₀.2.2 hv)
      rw [hf.first] at hu
      have he' := pathPrepend hh rfl hu (.inr h₀.1) (hs.apartRow hi ha hq hx' ho)
      exact pathPrepend he' rfl h₁ (.inl hx) (fun h =>
        (List.mem_cons.mp h).elim (adjNe h₁) (hs.apartHub hi ha hq hx ho))
end Slotting

theorem twoRuns (hs : Slotting G A B (plusRoot A v) f g) (hv : ¬A v)
    (ha : apart A B) (hp : (P++Q).Nodup) (he : verts (P++Q)=A)
    (hf : Following f (v::(P++Q))) (hi : P.head?=some i) (hj : Q.head?=some j) :
    ∃ D E, pathOn G (unionV A B) D ∧ pathOn G (unionV A B) E ∧
      D.length=2*P.length+1 ∧ E.length=2*Q.length ∧ E.head?=some j ∧
      apart (verts D) (verts E) := by
  have h₀ : inside (verts P) A :=
    fun a hh => he ▸ (show verts (P++Q) a from List.mem_append_left _ hh)
  have h₁ : inside (verts Q) A :=
    fun a hh => he ▸ (show verts (P++Q) a from List.mem_append_right _ hh)
  have hu : inside A (plusRoot A v) := fun _ h => .inr h
  have hw : plusRoot A v v := .inl rfl
  obtain ⟨hP,hQ,_⟩ := List.nodup_append.mp hp
  obtain ⟨h₃,h₄⟩ := hf.drop.split
  have hc := hs.realize hu ha h₀ h₃ hP (by intro he;subst P;simp at hi)
  have hd := hs.realize hu ha h₁ h₄ hQ (by intro he;subst Q;simp at hj)
  have hv' : f v=i := by
    cases P with
    | nil => simp at hi
    | cons a P => simp at hi;subst a;exact hf.first
  have he' := hs.2 _ hw
  have hj' := he'.2.2 (show A (f v) by rw [hv'];exact h₀ _ (headMember hi))
  rw [hv'] at hj'
  have h' := pathPrepend hc ((weaveHead g P).trans hi) (adjSym hj') (.inr he'.1)
    (hs.apartRow hu ha h₀ hw (fun h => hv (h₀ _ h)))
  refine ⟨_,_,h',hd,by rw [List.length_cons,weaveLength],weaveLength g Q,
    (weaveHead g Q).trans hj,?_⟩
  intro x h
  rcases List.mem_cons.mp h with rfl|hh
  · exact hs.apartRow hu ha h₁ hw (fun h => hv (h₁ _ h))
  exact hs.separate hu ha h₀ h₁ (splitDifferent hp) _ hh


theorem twoRunsPack (hs : Slotting G A B (plusRoot A v) f g) (hv : ¬A v)
    (ha : apart A B) (hp : (P++Q).Nodup) (he : verts (P++Q)=A)
    (hf : Following f (v::(P++Q))) (hi : P.head?=some i) (hj : Q.head?=some j)
    (hseed : pathOn G (allV n) C) (hend : C.getLast?=some x)
    (hjoin : adj G x j) (hd : apart (verts C) (unionV A B)) :
    Packs G (allV n) [2*P.length+1,C.length+2*Q.length] := by
  obtain ⟨L,R,hL,hR,hl,hr,hh,hd'⟩ := twoRuns hs hv ha hp he hf hi hj
  have h' := joinedPath (vertexSupport hseed) hR hend hh hjoin hd
    (fun _ _ => trivial) (fun _ _ => trivial)
  have h₀ := pairOfPaths hL h' (by
    intro a hu hh
    rcases List.mem_append.mp hh with ha|ha
    · exact hd _ ha (hL.2.2.1 _ hu)
    exact hd' _ hu ha)
  rwa [hl,List.length_append,hr] at h₀

/-- The two lists are assembled simultaneously after the genuine prefix.
The first odd block may have any order at least five. -/
theorem oneChainHall (ha : apart A B) (hn : 4≤card A)
    (hm : 8≤card B) (hl : card A+4≤card B) (hd : holes G A B≤card B+1)
    (hf : ∀ i, A i → 2≤card (into G B i))
    (hseed : pathOn G (allV n) C) (hend : C.getLast?=some x)
    (hjoin : 2≤card (into G A x)) (he : apart (verts C) (unionV A B))
    (hk : 2≤k) (hn' : 1≤m) (ht : card A=k+m) :
    Packs G (allV n) [2*k+1,C.length+2*m] := by
  obtain ⟨z,hz⟩ := weakestAt G B (show 0<card A by omega)
  obtain ⟨j,hj,hne⟩ := cardPos (S:=without (into G A x) z) (by
    by_cases h : into G A x z
    · have := removeOneCard h;omega
    have h' : without (into G A x) z=into G A x := by
      funext a;apply propext;simp [without];grind
    rw [h'];omega)
  obtain ⟨i,hi,hi₁,hi₂,hi₃⟩ := weakLink ha hz.1 hj.1 hne.symm hn (hf _ hz.1) hd
  obtain ⟨P,Q,hp,hq,hp',hq'⟩ := prescribedOrder hk hn' ht hz.1 hi hj.1 hi₂.symm hne.symm hi₁
  have hv : ¬A x := fun h => he x (List.mem_reverse.mp
    (headMember (List.head?_reverse.trans hend))) (.inl h)
  obtain ⟨f,g,h₁,h₂⟩ := simpleSlotOrder ha hm hl hd hv hz (hf _ hz.1) hi₃ hp hq rfl
  have h₃ := twoRunsPack (P:=z::i::P) (Q:=j::Q) h₂ hv ha hp hq h₁
    rfl rfl hseed hend hj.2 he
  rwa [hp',hq'] at h₃

end
end MixedForest
