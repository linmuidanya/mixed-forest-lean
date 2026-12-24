import MixedForest.Along

/-! # One private index per hub chain -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

structure HubRing (P : WalkList n) (z : Fin n) (f : Fin n → Fin n) : Prop where
  nd : (z::P).Nodup
  distinct : distinctOn f (verts (z::P))
  order : Following f (z::P)
  close : Following f (P++[z])
  beginAt : P.head?=some (f z)
  onward : ∀ i∈P, beside P i (f i) ∨ f i=z

theorem hubRing (hp : P.Nodup) (hn : z∉P) (he : P≠[]) :
    ∃ f, HubRing P z f := by
  have hd := List.nodup_cons.mpr ⟨hn,hp⟩
  obtain ⟨f,hf⟩ := nodupAssign hd (shiftPerm _).length_eq
  have h₁ : Following f (z::P) := by
    rintro L i j Q hh
    rw [hh] at hf
    have hx := spinMap (L:=L) hf
    simp only [List.cons_append,List.map_cons,shift,List.cons.injEq] at hx
    exact hx.1
  have h₂ : Following f (P++[z]) := by
    rintro L i j Q h
    have hh : z::P++[z]=z::(L++i::j::Q) := by simp [h]
    have hm : ((z::P)++[z]).map f=(P++[z])++[f z] := by
      rw [List.map_append,hf];rfl
    rw [hh,h] at hm
    have h₄ : (z::L).map f ++ (i::j::Q).map f =
        (L++[i]) ++ j::(Q++[f z]) := by simpa only [List.map_cons,List.map_append,List.cons_append,
          List.nil_append,List.append_assoc] using hm
    have ht := List.append_inj h₄ (by simp)
    exact (List.cons.inj ht.2).1
  have h₃ : P.head?=some (f z) := by
    cases P with
    | nil => contradiction
    | cons i P => rw [h₁.first];rfl
  have hh : ((z::P).map f).Nodup := hf.symm ▸ ((shiftPerm _).nodup_iff.mp hd)
  refine ⟨_,hd,fun _ _ hi hj => nodupInject hh hi hj,h₁,h₂,h₃,?_⟩
  intro i hi
  obtain ⟨L,Q,hQ⟩ := List.append_of_mem hi
  cases Q with
  | nil => exact .inr (h₂ L _ _ [] (by simp [hQ]))
  | cons j Q =>
    have h := h₁.drop L _ _ Q hQ
    exact .inl ⟨L,Q,by rwa [h]⟩


namespace HubRing
variable (h : HubRing P z f)
include h

theorem loc (i) (hi : verts (z::P) i) :
    verts (z::P) (f i) ∧ i≠f i := by
  have hn := List.nodup_cons.mp h.nd
  rcases List.mem_cons.mp hi with rfl|hi
  · have hm := List.mem_of_mem_head? h.beginAt
    exact ⟨List.mem_cons_of_mem _ hm, fun he => hn.1 (he.symm ▸ hm)⟩
  rcases h.onward i hi with he|he
  · exact ⟨List.mem_cons_of_mem _ he.mem.2,he.different hn.2⟩
  rw [he]
  exact ⟨List.mem_cons_self ..,fun he' => hn.1 (he' ▸ hi)⟩

theorem regular (ha : inside (verts P) A) (i) (hi : verts (z::P) i) :
    i≠f i ∧ (A i ∨ A (f i)) := by
  refine ⟨(h.loc _ hi).2,?_⟩
  rcases List.mem_cons.mp hi with rfl|hi
  · exact .inr (ha _ (List.mem_of_mem_head? h.beginAt))
  exact .inl (ha _ hi)

theorem centers (hz : ¬A z) (hw : Wired G U W P) (hi : inside I (verts (z::P))) :
    ∃ g, Slotting G A W (central A U I f) f g := by
  obtain ⟨g,hg,ha⟩ := hw
  have h₁ (i) (he : central A U I f i) : beside P i (f i) := by
    have h₂ := (List.mem_cons.mp (hi _ he.1)).resolve_left
      (fun h => hz (h ▸ he.2.1))
    exact (h.onward _ h₂).resolve_right (fun h => hz (h ▸ he.2.2.1))
  have ht : inside (central A U I f) (wiredFrom P U) := fun i he => ⟨_,h₁ i he,he.2.2.2⟩
  refine ⟨g,fun i j hh hk => hg i j (ht _ hh) (ht _ hk),?_⟩
  intro i he
  have hh := ha _ _ (h₁ i he) he.2.2.2
  exact ⟨hh.1.1,fun _ => hh.1.2,fun _ => hh.2.2⟩

theorem endAt (he : P.getLast?=some i) : f i=z := by
  obtain ⟨L,hl⟩ := List.getLast?_eq_some_iff.mp he
  exact h.close L _ _ [] (by simp [hl])

end HubRing

def emptyRows (n : Nat) : VSet n := fun _ => False

theorem emptyRowsCard (n : Nat) : card (emptyRows n)=0 := by
  apply Nat.eq_zero_of_not_pos;intro hi
  obtain ⟨_,h⟩ := cardPos hi;exact h


theorem plannedOdd (ha : apart A S) (hd : P.Nodup) (hi : inside (verts P) A)
    (hz : ¬A z) (hh : P.head?=some x) (hl : P.getLast?=some y)
    (hne : x≠y) (hw : Wired G U W P) :
    Planned G A S U W (verts (z::P)) (emptyRows n) [2*P.length+1] (P.length+1) 2 := by
  have hn : z∉P := fun h => hz (hi _ h)
  obtain ⟨f,hf⟩ := hubRing hd hn (by rintro rfl; contradiction)
  have h₁ : f z=x := Option.some.inj (hf.beginAt.symm.trans hh)
  have h₂ := hf.endAt hl
  have hx := List.mem_of_mem_head? hh
  have hy := List.mem_of_getLast? hl
  refine ⟨_,f,fun i h => h,fun i h => (hf.loc i h).1,hf.distinct,hf.regular hi,
    cardList hf.nd,?_,hf.centers hz hw (fun _ h => h),?_⟩
  · have h₃ : solo A (verts (z::P)) f x :=
      ⟨z,List.mem_cons_self ..,.inr ⟨h₁.symm,hz,by rw [h₁];exact hi _ hx⟩⟩
    have h₄ : solo A (verts (z::P)) f y :=
      ⟨y,List.mem_cons_of_mem _ hy,.inl ⟨rfl,hi _ hy,by rw [h₂];exact hz⟩⟩
    have := removeOneCard h₃
    have := removeOneCard (show without (solo A (verts (z::P)) f) x y from ⟨h₄,hne.symm⟩)
    omega
  intro g hg
  exact (hg.oddOn ha (fun _ h => h) hi hf.order hf.nd).mono (fun _ h => .inr h)

end
end MixedForest
