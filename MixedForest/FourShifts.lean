import MixedForest.ShiftTests

/-! # Averaging four disjoint translates of different exterior rows -/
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


theorem contactsRestrict {A : VSet n} (ha : apart A B) (hl : k≤card A)
    (ht : a*card A<k*contacts G A B) (hk : 0<k) :
    ∃ U, inside U A ∧ card U=k ∧ a<contacts G U B := by
  by_cases he : k=card A
  · exact ⟨A,fun _ h => h,he.symm,Nat.lt_of_mul_lt_mul_left
      (by rw [Nat.mul_comm a,←he] at ht;exact ht : k*a<k*contacts G A B)⟩
  have hh : ∃ x, A x ∧ a*card (without A x)<k*contacts G (without A x) B := by
    apply Classical.byContradiction;intro hn
    have hg : ∀ x, A x → a/k+1≤card (into G B x) := by
      intro x hx
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul hk).mpr
      have h₁ := contacts_step G ha hx
      have h₂ := removeOneCard hx
      have h₃ : k*contacts G (without A x) B≤a*card (without A x) :=
        Nat.le_of_not_gt (fun h => hn ⟨x,hx,h⟩)
      rw [←h₂,h₁,Nat.mul_add,Nat.mul_add,Nat.mul_one] at ht
      rw [Nat.mul_comm (card _)]
      omega
    obtain ⟨x,hx⟩ := cardPos (show 0<card A by omega)
    have h₀ := removeOneCard hx
    have h₁ := contactsMin (G:=G) (A:=without A x) (B:=B)
      (fun _ h => ha _ h.1) (fun _ h => hg _ h.1)
    have h₂ := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (a/k))
    have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (show 0<card (without A x) by omega)
    have h₄ := Nat.mul_le_mul_left k h₁
    exact hn ⟨x,hx,by grind⟩
  obtain ⟨x,hx,hm⟩ := hh
  have := removeOneCard hx
  obtain ⟨U,hu,he',ht'⟩ := contactsRestrict (A:=without A x)
    (fun _ h => ha _ h.1) (by omega) hm hk
  exact ⟨U,fun _ h => (hu _ h).1,he',ht'⟩
termination_by card A
decreasing_by omega

structure Quadruple (F : List Nat) (a d k : Nat) : Prop where
  order : 0<a ∧ a<d ∧ d<k ∧ k+2<F.sum
  one : Unusable F a
  two : Unusable F d
  three : Unusable F k
  four : Unusable F (d-a)
  five : Unusable F (k-a)
  six : Unusable F (k-d)

theorem fourDisjoint (h₁ : apart X A) (h₂ : apart X B) (h₃ : apart X U)
    (h₄ : apart A B) (h₅ : apart A U) (h₆ : apart B U)
    (hx : inside X S) (ha : inside A S) (hb : inside B S) (hu : inside U S) :
    card X+card A+card B+card U≤card S := by
  have hm : apart (unionV X A) B := fun v h => h.elim (h₂ v) (h₄ v)
  have hn : apart (unionV (unionV X A) B) U :=
    fun v h => h.elim (fun h' => h'.elim (h₃ v) (h₅ v)) (h₆ v)
  rw [←sizeDisjoint h₁,←sizeDisjoint hm,←sizeDisjoint hn]
  exact cardMono (fun v h =>
    h.elim (fun h' => h'.elim (fun h'' => h''.elim (hx v) (ha v)) (hb v)) (hu v))

theorem Orbit.quad (h : Orbit G (allV n) C f) (hav : ¬Packs G (allV n) F)
    (hl : C.length+2=F.sum) (hF : Quadruple F a d k)
    (hx : x∉C) (hy : y∉C) (hu : u∉C) (hv : v∉C)
    (h₁ : x≠y) (h₂ : x≠u) (h₃ : x≠v) (h₄ : y≠u) (h₅ : y≠v) (h₆ : u≠v) :
    card (into G (verts C) x)+card (into G (verts C) y)+
      card (into G (verts C) u)+card (into G (verts C) v) ≤ C.length := by
  obtain ⟨_,_,_,_⟩ := hF.order
  have hi (x) : inside (into G (verts C) x) (verts C) := fun _ h => h.1
  have hh (x j) : inside (forward (jump f j) (into G (verts C) x)) (verts C) := by
    rintro _ ⟨v,hv,rfl⟩
    exact h.jumpIn hv.1 j
  have he := fourDisjoint
    (h.shiftApart hav hl (a:=0) (d:=a) (by omega) (by omega) hF.one hx hy h₁)
    (h.shiftApart hav hl (by omega) (by omega) hF.two hx hu h₂)
    (h.shiftApart hav hl (by omega) (by omega) hF.three hx hv h₃)
    (h.shiftApart hav hl (by omega) (by omega) hF.four hy hu h₄)
    (h.shiftApart hav hl (by omega) (by omega) hF.five hy hv h₅)
    (h.shiftApart hav hl (by omega) (by omega) hF.six hu hv h₆)
    (hh x 0) (hh y a) (hh u d) (hh v k)
  rw [h.jumpCard (hi x),h.jumpCard (hi y),h.jumpCard (hi u),h.jumpCard (hi v),
    cardList h.best.1.2.1] at he
  exact he


theorem RimCase.quad (h : RimCase c F q b η G C x f p w μ E)
    (hF : Quadruple F a d k) (hw : 4≤w) : 4*E≤(2*b+q+2)*w := by
  rw [h.total,h.width,←h.length]
  apply Nat.le_of_not_gt;intro hh
  have hs : apart (outside (verts C)) (verts C) := fun _ hm h => hm h
  obtain ⟨U,hu,hn,ht⟩ := contactsRestrict hs (by rw [←h.width]; omega) hh (by omega)
  have h₀ : apart U (verts C) := fun _ h => hs _ (hu _ h)
  obtain ⟨a,ha⟩ := cardPos (show 0<card U by omega)
  have h₁ := removeOneCard ha
  obtain ⟨b,hb⟩ := cardPos (show 0<card (without U a) by omega)
  have h₂ := removeOneCard hb
  obtain ⟨i,hi⟩ := cardPos (show 0<card (without (without U a) b) by omega)
  have h₃ := removeOneCard hi
  obtain ⟨j,hj⟩ := cardPos (show 0<card (without (without (without U a) b) i) by omega)
  have h₄ := removeOneCard hj
  have hd {S : VSet n} {x} (he : apart S (verts C)) : apart (without S x) (verts C) :=
    fun _ h => he _ h.1
  rw [contacts_step G h₀ ha,contacts_step G (hd h₀) hb,
    contacts_step G (hd (hd h₀)) hi, contacts_step G (hd (hd (hd h₀))) hj] at ht
  have h₅ := contactsMax (G:=G) (hd (x:=j) (hd (x:=i) (hd (x:=b) (hd (x:=a) h₀))))
    (k:=n) (fun _ _ => cardLe _)
  rw [show card (without (without (without (without U a) b) i) j)=0 by omega,Nat.mul_zero] at h₅
  have he := h.orbit.quad (fun hp => h.avoids (hp.rainbowCopy h.model))
    h.space.2.2.1 hF (hu _ ha) (hu _ hb.1) (hu _ hi.1.1) (hu _ hj.1.1.1)
    hb.2.symm hi.1.2.symm hj.1.1.2.symm hi.2.symm hj.1.2.symm hj.2.symm
  omega

theorem fiveQuad (hf : 5∈F) (hl : 8<F.sum) : Quadruple F 2 4 6 := by
  have hh : F.Perm ([5]++F.erase 5) := List.perm_cons_erase hf
  have h₂ : Unusable F 2 := ⟨_,_,hh,.inl rfl⟩
  have h₄ : Unusable F 4 := ⟨_,_,hh,.inr (.inl rfl)⟩
  have h₆ : Unusable F 6 := ⟨_,_,hh,.inr (.inr rfl)⟩
  exact ⟨⟨by decide,by decide,by decide,hl⟩,h₂,h₄,h₆,h₂,h₄,h₂⟩

end
end MixedForest
