import MixedForest.CommonTriple

/-! # Assigning rows to several ordered blocks with one Hall matching -/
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


/-- Ring labels are used as indices. Extra indices mark the initial
singleton slots of odd paths and require no vertex of their own. -/
def usedRows (A : VSet n) (g : Fin n → Fin n) (P : WalkList n) : VSet n :=
  fun i => (A i ∧ i∈P) ∨ ∃ j∈P, g j=i

theorem slotAll (ha : apart A B) (hf : distinctOn f I) (hz : Fin n)
    (hd : ∀ j:Nat, 1≤j → j≤card I → holes G A B<((j+1)/2)*(card B+1-j)) :
    ∃ g, Slotting G A B I f g := by
  have h (U) (hi : inside U I) : card U≤card (hallChoices (slot G A B f) U) := by
    apply Nat.le_of_not_gt;intro hh
    exact (Nat.not_lt_of_ge (slotLoss ha hf hi hh)) (hd _ (by omega) (cardMono hi))
  obtain ⟨g,hg,hj⟩ := hallSubset hz _ I _ (Nat.le_refl _) h
  exact ⟨g,hj,hg⟩

theorem fillThrough (ha : apart A B) (hP : (P++Q).Nodup)
    (hd : ∀ j:Nat, 1≤j → j≤P.length → holes G A B<((j+1)/2)*(card B+1-j)) :
    ∃ f g, Following f (P++Q) ∧ Slotting G A B (verts P) f g := by
  obtain ⟨f,hf,h₁⟩ := followingList hP
  have hv : distinctOn f (verts P) :=
    fun _ _ hi hj => h₁ _ _ (List.mem_append_left _ hi) (List.mem_append_left _ hj)
  by_cases hn : 0<n
  · obtain ⟨g,hg⟩ := slotAll ha hv ⟨0,hn⟩ (by rw [cardList (List.nodup_append.mp hP).1];exact hd)
    exact ⟨f,g,hf,hg⟩
  exact ⟨f,f,hf,hv,fun i => by have := i.isLt;omega⟩

theorem smallSlotPrice (hm : 5≤m) (hl : ℓ+1≤m) (hd : D≤3)
    (hj : 1≤k) (hk : k≤ℓ) : D<((k+1)/2)*(m+1-k) := by
  by_cases h : 2<k
  · have := Nat.mul_le_mul (show 2≤(k+1)/2 by omega) (show 2≤m+1-k by omega)
    omega
  rw [show (k+1)/2=1 by omega];omega

namespace Slotting
variable (hs : Slotting G A B I f g)
include hs

theorem shrink (ha : inside U A) (hi : inside T I) : Slotting G U B T f g := by
  refine ⟨fun _ _ hh hv => hs.1 _ _ (hi _ hh) (hi _ hv),?_⟩
  intro i hh
  have hx := hs.2 _ (hi _ hh)
  exact ⟨hx.1,fun hu => hx.2.1 (ha _ hu),fun hu => hx.2.2 (ha _ hu)⟩

theorem used (hp : inside (verts P) I) : inside (usedRows A g P) (unionV A B) := by
  rintro i (⟨ha,_⟩|⟨j,hj,rfl⟩)
  · exact .inl ha
  exact .inr (hs.2 j (hp _ hj)).1

theorem distinctUse (ha : apart A B) (hp : inside (verts P) I)
    (hq : inside (verts Q) I) (hd : apart (verts P) (verts Q)) :
    apart (usedRows A g P) (usedRows A g Q) := by
  rintro z (⟨hz,hz'⟩|⟨i,hi,rfl⟩) (⟨hw,hw'⟩|⟨j,hj,he⟩)
  · exact hd _ hz' hw'
  · exact ha _ hz (he ▸ (hs.2 j (hq _ hj)).1)
  · exact ha _ hw (hs.2 i (hp _ hi)).1
  · exact hd i hi ((hs.1 _ _ (hq _ hj) (hp _ hi) he) ▸ hj)

theorem weaveOn (ha : apart A B) (hp : inside (verts P) I) (hi : inside (verts P) A)
    (hf : Following f P) (hn : P.Nodup) (he : P≠[]) :
    pathOn G (usedRows A g P) (weave g P) := by
  have ht := (hs.shrink hi hp).realize (fun _ h => h)
    (B:=B) (fun _ h => ha _ (hi _ h)) (fun _ h => h) hf hn he
  refine ⟨ht.1,ht.2.1,?_,ht.2.2.2⟩
  intro i hh
  rcases weaveMem hh with h|h
  · exact .inl ⟨hi _ h,h⟩
  exact .inr h

theorem oddOn (ha : apart A B) (hp : inside (verts (z::P)) I)
    (hi : inside (verts P) A) (hf : Following f (z::P)) (hn : (z::P).Nodup) :
    Packs G (usedRows A g (z::P)) [2*P.length+1] := by
  have hz := hp z (by simp [verts])
  have hc : inside (verts P) I := fun _ h => hp _ (List.mem_cons_of_mem _ h)
  have hw : usedRows A g (z::P) (g z) := .inr ⟨z,by simp,rfl⟩
  cases P with
  | nil => exact Packs.single (singletonOn hw) rfl
  | cons i P =>
    obtain ⟨ho,hn⟩ := List.nodup_cons.mp hn
    have ht := hs.weaveOn ha hc hi hf.drop hn (by simp)
    have hs' := hs.2 z hz
    have hh := hs'.2.2 (show A (f z) by rw [hf.first];exact hi _ (by simp [verts]))
    rw [hf.first] at hh
    have hx : inside (usedRows A g (i::P)) (usedRows A g (z::i::P)) := by
      rintro j (⟨hj,hj'⟩|⟨a,ha',rfl⟩)
      · exact .inl ⟨hj,List.mem_cons_of_mem _ hj'⟩
      exact .inr ⟨a,List.mem_cons_of_mem _ ha',rfl⟩
    apply Packs.single (pathPrepend (pathWiden ht hx) (by rw [weaveHead];rfl)
      (adjSym hh) hw ?_) (by rw [List.length_cons,weaveLength])
    intro he
    rcases weaveMem he with h|⟨j,hj,he⟩
    · exact ha _ (hi _ h) hs'.1
    exact ho (hs.1 _ _ (hc _ hj) hz he ▸ hj)
end Slotting


theorem rowSlotPrice (hl : ℓ+1≤m) (hd : D+2≤m)
    (hj : 1≤k) (hk : k≤ℓ) : D<((k+1)/2)*(m+1-k) := by
  by_cases hx : k=1
  · subst k;simp;omega
  have hh : 2*(m-1)≤k*(m+1-k) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show k+1≤m by omega)
    rw [hb,show k+1+b+1-k=2+b by omega,show k+1+b-1=k+b by omega,ha]
    grind
  have := Nat.mul_le_mul_right (m+1-k) (show k≤2*((k+1)/2) by omega)
  rw [Nat.mul_assoc] at this
  omega

theorem useLeft : inside (usedRows A g P) (usedRows A g (P++Q)) := by
  rintro i (⟨hi,he⟩|⟨j,hj,rfl⟩)
  · exact .inl ⟨hi,List.mem_append_left _ he⟩
  exact .inr ⟨j,List.mem_append_left _ hj,rfl⟩

theorem useRight : inside (usedRows A g Q) (usedRows A g (P++Q)) := by
  rintro i (⟨hi,he⟩|⟨j,hj,rfl⟩)
  · exact .inl ⟨hi,List.mem_append_right _ he⟩
  exact .inr ⟨j,List.mem_append_right _ hj,rfl⟩

theorem appendApart (h : (P++Q).Nodup) : apart (verts P) (verts Q) :=
  fun _ hp hq => (List.nodup_append.mp h).2.2 _ hp _ hq rfl

def OddLayout (A : VSet n) (F : List Nat) (P : WalkList n) : Prop :=
  ∀ {B : VSet n} {G : Graph n} {f g : Fin n → Fin n}, apart A B →
    Following f P → Slotting G A B (verts P) f g → Packs G (usedRows A g P) F

theorem oddScript (hF : ∀ i∈F, i%2=1) (hp : inside (verts P) A)
    (hd : (Q++P).Nodup) (hq : Q.length=F.length) (hm : P.length=matchingBudget F) :
    ∃ L, L.Perm (Q++P) ∧ OddLayout A F L := by
  induction F generalizing P Q with
  | nil =>
    exact ⟨_,List.Perm.refl _,fun _ _ _ => ⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩⟩
  | cons k F ih =>
    cases Q with
    | nil => simp at hq
    | cons z Q =>
      have ho := hF k (by simp)
      simp only [matchingBudget] at hm
      obtain ⟨U,V,rfl,hU⟩ := splitAtNumber (P:=P) (k:=k/2) (by omega)
      have hχ : (z::U++(Q++V)).Perm ((z::Q)++(U++V)) := by
        simp only [List.cons_append,←List.append_assoc]
        exact ((List.perm_append_comm (l₁:=U) (l₂:=Q)).append_right V).cons z
      have hn := hχ.nodup_iff.mpr hd
      have hi : inside (verts U) A := fun _ h => hp _ (List.mem_append_left _ h)
      have hv : inside (verts V) A := fun _ h => hp _ (List.mem_append_right _ h)
      obtain ⟨L,hL,hl⟩ := ih (fun i h => hF i (by simp [h])) hv
        (List.nodup_append.mp hn).2.1 (by simpa using hq)
        (by rw [List.length_append] at hm;omega)
      have he := (hL.append_left (z::U)).trans hχ
      have ht := he.nodup_iff.mpr hd
      refine ⟨_,he,?_⟩
      intro B G f g ha hf hs
      obtain ⟨hf₁,hf₂⟩ := hf.split
      have h₁ : inside (verts (z::U)) (verts ((z::U)++L)) := fun _ h => List.mem_append_left _ h
      have h₂ : inside (verts L) (verts ((z::U)++L)) := fun _ h => List.mem_append_right _ h
      have h₃ := hs.oddOn ha h₁ hi hf₁ (List.nodup_append.mp ht).1
      rw [show 2*U.length+1=k by omega] at h₃
      have h₄ := hl ha hf₂ (hs.shrink (fun _ h => h) h₂)
      exact (h₃.append h₄ (hs.distinctUse ha h₁ h₂ (appendApart ht))).mono
        (fun _ h => h.elim (useLeft _) (useRight _))

end
end MixedForest
