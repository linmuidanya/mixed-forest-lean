import MixedForest.PairBoundary

/-! # Alternating exchange for perfect matchings -/

namespace MixedForest
open EvenForest Classical
noncomputable section
variable {α : Type} {E H : α → α → Prop} {V U W D A B : List α} {a b c x y z : α}


def pairNodes (e : α × α) : List α := [e.1,e.2]

def Matched (E : α → α → Prop) (A : List α) : Prop :=
  ∃ L : List (α × α), A.Perm (L.flatMap pairNodes) ∧ ∀ e∈L, E e.1 e.2

theorem matchNil (E : α → α → Prop) : Matched E [] := ⟨[],by simp,by simp⟩

theorem Matched.perm (h : Matched E A) (p : A.Perm B) : Matched E B := by
  obtain ⟨M,hM,hp⟩ := h
  exact ⟨M,p.symm.trans hM,hp⟩

theorem Matched.plus (h : Matched E A) (g : Matched E B) : Matched E (A++B) := by
  obtain ⟨M,hM,hp⟩ := h
  obtain ⟨L,hL,hq⟩ := g
  refine ⟨M++L,by rw [List.flatMap_append];exact hM.append hL,?_⟩
  exact fun e he => (List.mem_append.mp he).elim (hp e) (hq e)

theorem Matched.push (h : Matched E A) (he : E a b) : Matched E (a::b::A) := by
  obtain ⟨M,hM,hp⟩ := h
  exact ⟨(a,b)::M,(hM.cons b).cons a,by
    intro e h;rcases List.mem_cons.mp h with rfl|hi
    · exact he
    exact hp _ hi⟩

theorem Matched.even (h : Matched E A) : A.length % 2 = 0 := by
  obtain ⟨M,hM,hp⟩ := h
  rw [hM.length_eq];clear hM hp
  induction M with
  | nil => rfl
  | cons e L ih => simp only [List.flatMap_cons,pairNodes,List.cons_append,List.nil_append,List.length_cons];omega

theorem Matched.front (h : Matched E (a::A)) (hs : ∀ i j, E i j → E j i) :
    ∃ b B, A.Perm (b::B) ∧ E a b ∧ Matched E B := by
  obtain ⟨L,hL,hp⟩ := h
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp (hL.mem_iff.mp (List.mem_cons_self ..))
  have hm := hL.trans ((List.perm_cons_erase he).flatMap_right pairNodes)
  let B := (L.erase e).flatMap pairNodes
  have hb : Matched E B :=
    ⟨_,.refl _,fun i hi => hp i (List.mem_of_mem_erase hi)⟩
  change (a::A).Perm (e.1::e.2::B) at hm
  simp only [pairNodes,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨_,B,hm.cons_inv,hp _ he,hb⟩
  exact ⟨_,B,(hm.trans (.swap _ _ _)).cons_inv,hs _ _ (hp _ he),hb⟩

/-- Starting at a vertex covered only by the first matching, alternate
until one matching can move its unmatched vertex or the other can gain a pair. -/
theorem matchExchange {a : α} {A B : List α} (hs : ∀ i j, E i j → E j i)
    (h : Matched E (a::A)) (g : Matched E B)
    (ha : a∉A) (hd : A.Nodup) (hb : B.Nodup) (hn : a∉B) :
    (∃ z,z∈B ∧ z∉a::A ∧ Matched E (z::A)) ∨
      ∃ z,z∈A ∧ z∉B ∧ Matched E (a::z::B) := by
  obtain ⟨x,U,hU,he,hM⟩ := h.front hs
  have hu := List.nodup_cons.mp (hU.nodup_iff.mp hd)
  have hx := hU.mem_iff.mpr (List.mem_cons_self ..)
  by_cases hi : x∈B
  · have hv := List.perm_cons_erase hi
    have hw := List.nodup_cons.mp (hv.nodup_iff.mp hb)
    rcases matchExchange hs (g.perm hv) hM hw.1 hw.2 hu.2 hu.1 with
      ⟨z,hz,hnz,hm⟩ | ⟨z,hz,hnz,hm⟩
    · refine .inr ⟨z,hU.mem_iff.mpr (List.mem_cons_of_mem _ hz),fun h => hnz (hv.mem_iff.mp h),?_⟩
      exact (hm.push he).perm (((List.Perm.swap z x _).trans (hv.symm.cons z)).cons a)
    · have hz' := hv.mem_iff.mpr (List.mem_cons_of_mem _ hz)
      have hza : z≠a := by rintro rfl;contradiction
      refine .inl ⟨z,hz',fun h => hnz ((List.mem_cons.mp (hU.mem_iff.mp ((List.mem_cons.mp h).resolve_left hza))).resolve_left (fun he => hw.1 (he ▸ hz))),?_⟩
      exact hm.perm ((List.Perm.swap z x _).trans (hU.symm.cons z))
  exact .inr ⟨_,hx,hi,g.push he⟩
termination_by A.length+B.length
decreasing_by
  have := hU.length_eq
  have := hv.length_eq
  simp only [List.length_cons] at *;omega

end
end MixedForest
