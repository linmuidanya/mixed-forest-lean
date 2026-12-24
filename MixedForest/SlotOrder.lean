import MixedForest.Slots

/-! # Ordering the hub labels and their free positions -/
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


def Following (f : Fin n → Fin n) (C : WalkList n) :=
  ∀ (P : WalkList n) i j (Q : WalkList n), C=P++i::j::Q → f i=j

theorem Following.split (h : Following f (P++Q)) : Following f P ∧ Following f Q := by
  constructor
  · rintro L i j R rfl
    exact h L i j (R++Q) (by simp)
  · rintro L i j R rfl
    exact h (P++L) i j R (by simp)

theorem Following.first (h : Following f (i::j::P)) : f i=j :=
  h [] i j P rfl

theorem Following.drop (h : Following f (i::P)) : Following f P :=
  (show Following f ([i]++P) from h).split.2

theorem followingList (hp : P.Nodup) :
    ∃ f, Following f P ∧ distinctOn f (verts P) := by
  obtain ⟨f,hf⟩ := nodupAssign hp (shiftPerm P).length_eq
  have hd : (P.map f).Nodup := hf.symm ▸ ((shiftPerm P).nodup_iff.mp hp)
  refine ⟨f,?_,fun _ _ ha hb => nodupInject hd ha hb⟩
  rintro L i j Q rfl
  have hh := spinMap (L:=L) hf
  simp only [List.cons_append,List.map_cons,shift,List.cons.injEq] at hh
  exact hh.1

theorem prescribedOrder (h : 2≤k) (hm : 1≤m) (ha : card A=k+m)
    (hi : A i) (hj : A j) (hx : A x)
    (he : i≠j) (he' : i≠x) (he'' : j≠x) :
    ∃ P Q, (i::j::P++x::Q).Nodup ∧ verts (i::j::P++x::Q)=A ∧
      (i::j::P).length=k ∧ (x::Q).length=m := by
  let U := without (without (without A i) j) x
  have hj' : without A i j := ⟨hj,he.symm⟩
  have hx' : without (without A i) j x := ⟨⟨hx,he'.symm⟩,he''.symm⟩
  have hc : card U+3=k+m := by
    have := removeOneCard hi;have := removeOneCard hj';have := removeOneCard hx'
    unfold U;omega
  obtain ⟨V,hv,hl⟩ := smallerSet (A:=U) (k:=k-2) (by omega)
  have hh := cardSubtract hv
  have ht (a) (h : V a) : A a ∧ a≠i ∧ a≠j ∧ a≠x :=
    ⟨(hv a h).1.1.1,(hv a h).1.1.2,(hv a h).1.2,(hv a h).2⟩
  refine ⟨vertices V,vertices (diffV U V),?_,?_,?_,?_⟩
  · have hd : (vertices V++x::vertices (diffV U V)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨distinctVertices _,List.nodup_cons.mpr ⟨?_,distinctVertices _⟩,?_⟩
      · exact fun h => (vertexMem.mp h).1.2 rfl
      intro a hu b hb he;subst b
      have hv' := vertexMem.mp hu
      exact (List.mem_cons.mp hb).elim (ht a hv').2.2.2 (fun h => (vertexMem.mp h).2 hv')
    simp only [List.cons_append,List.nodup_cons]
    exact ⟨by simp [he,he',U,diffV,without];grind,by simp [he'',U,diffV,without];grind,hd⟩
  · funext a;apply propext
    simp [verts,vertexMem,U,without,diffV]
    grind
  · change card V+1+1=k;omega
  · change card (diffV U V)+1=m;omega

theorem simpleSlotOrder (ha : apart A B)
    (hm : 8≤card B) (hl : card A+4≤card B) (hd : holes G A B≤card B+1)
    (hv : ¬A v) (hz : Weakest G A B z) (hf : 2≤card (into G B z))
    (h₁ : 1≤card (shared G B z y))
    (hC : C.Nodup) (he : verts C=A) (hP : C=z::y::P) :
    ∃ f g, Following f (v::C) ∧ Slotting G A B (plusRoot A v) f g := by
  have hs : v∉C := by change ¬verts C v; rwa [he]
  obtain ⟨f,hf₀,hi⟩ := followingList (List.nodup_cons.mpr ⟨hs,hC⟩)
  have hv' : verts (v::C)=plusRoot A v := by
    rw [←he]; funext i;apply propext;simp [verts,plusRoot]
  rw [hv'] at hi
  have hfi : f v=z := by rw [hP] at hf₀;exact hf₀.first
  have hfz : f z=y := by rw [hP] at hf₀;exact hf₀.drop.first
  have hw : 1≤card (slot G A B f z) := Nat.le_trans h₁ (cardMono
    (fun _ hu => ⟨hu.1.1,fun _ => hu.1.2,fun _ => by rw [hfz];exact hu.2.2⟩))
  have hn' (i) (hu : plusRoot A v i) (hiz : i≠z) : 2≤card (slot G A B f i) := by
    rcases hu with rfl|hu
    · exact Nat.le_trans hf (cardMono (fun _ hj =>
        ⟨hj.1,fun h => (hv h).elim,fun _ => by rw [hfi];exact hj.2⟩))
    have hd' : 2≤card (into G B i) := Nat.le_trans hf (hz.2 i hu)
    by_cases ha' : A (f i)
    · by_cases h' : i=f i
      · exact Nat.le_trans hd' (cardMono
          (fun _ hj => ⟨hj.1,fun _ => hj.2,fun _ => by rw [←h'];exact hj.2⟩))
      have hn₁ : f i≠z := fun e => hv (hi i v (.inr hu) (.inl rfl) (e.trans hfi.symm) ▸ hu)
      exact Nat.le_trans (strongLink ha hz hu ha' h' hiz hn₁ hm hd)
        (cardMono fun _ hj => ⟨hj.1.1,fun _ => hj.1.2,fun _ => hj.2.2⟩)
    exact Nat.le_trans hd' (cardMono
      (fun _ hj => ⟨hj.1,fun _ => hj.2,fun h => (ha' h).elim⟩))
  obtain ⟨g,hg⟩ := slotFill ha hi hm (by rw [rootedCard hv];omega) hd z
    (fun i hu => by by_cases he : i=z
                    · rwa [he]
                    · exact Nat.le_trans (by decide : 1≤2) (hn' i hu he)) hn'
  exact ⟨f,g,hf₀,hg⟩

end
end MixedForest
