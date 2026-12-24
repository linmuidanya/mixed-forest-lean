import MixedForest.CrossSegment

/-! # Loss charged at either end of consecutive odd components -/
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


def LeadingLoss (A : VSet n) (k : Nat) (P : WalkList n) :=
  k/2 - (hits A (P.take (k-2)) + 1)

theorem leadingFirst (hh : P.length+2=k) (hk : k%2=1) (hm : 4≤k)
    (hs : Scattered A P) (hn : P.Nodup) (hL : P.head?=some i) (hR : P.getLast?=some j)
    (h₁ : ¬A i) (h₂ : ¬A j) (hl : k/2≤hits A P+1) :
    ∃ z Q, P=i::z::Q ∧ A z := by
  obtain ⟨z,Q,hq⟩ : ∃ z Q, P=i::z::Q := by
    cases P with
    | nil => simp at hL
    | cons u P =>
      simp at hL;subst u
      cases P with
      | nil => simp at hh;omega
      | cons z Q => exact ⟨z,Q,rfl⟩
  subst P
  refine ⟨z,Q,rfl,?_⟩
  apply Classical.byContradiction;intro hz
  obtain ⟨L,rfl⟩ : ∃ L, Q=L++[j] := by
    have hq : Q≠[] := by intro h;subst Q;simp at hh;omega
    rw [List.getLast?_cons_of_ne_nil (by simp : z::Q≠[]),List.getLast?_cons_of_ne_nil hq,
      List.getLast?_eq_some_getLast hq] at hR
    exact ⟨Q.dropLast,by rw [←Option.some.inj hR,List.dropLast_concat_getLast hq]⟩
  have h' := (hs.pieces (P:=[i,z]) (Q:=L++[j])).2.pieces.1.half
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2).1
  rw [show i::z::(L++[j])=[i,z]++(L++[j]) by rfl,hitsAppend,hitsAppend] at hl
  simp [hits,h₁,h₂,hz] at hl
  simp [hits] at h'
  simp at hh
  omega

theorem leadingLast (hh : P.length+2=k) (hk : k%2=1) (hm : 4≤k)
    (hs : Scattered A P) (hn : P.Nodup) (hL : P.head?=some i) (hR : P.getLast?=some j)
    (h₁ : ¬A i) (h₂ : ¬A j) (hl : k/2≤hits A P+1) :
    ∃ z Q, P=Q++[z,j] ∧ A z := by
  obtain ⟨z,Q,hq⟩ : ∃ z Q, P=Q++[z,j] := by
    have hp : P≠[] := by intro h;subst P;simp at hL
    have he : P.getLast hp=j := Option.some.inj ((List.getLast?_eq_some_getLast hp).symm.trans hR)
    have hd : P.dropLast≠[] := by
      intro h
      have := List.dropLast_concat_getLast hp
      rw [h] at this
      have := congrArg List.length this
      simp at this;omega
    exact ⟨P.dropLast.getLast hd,P.dropLast.dropLast,by rw [←he,show
      P.dropLast.dropLast++[P.dropLast.getLast hd,P.getLast hp] =
        (P.dropLast.dropLast++[P.dropLast.getLast hd])++[P.getLast hp] by simp,
      List.dropLast_concat_getLast hd,List.dropLast_concat_getLast hp]⟩
  subst P
  refine ⟨z,Q,rfl,?_⟩
  apply Classical.byContradiction;intro hz
  obtain ⟨L,rfl⟩ : ∃ L, Q=i::L := by
    cases Q with
    | nil => simp at hh;omega
    | cons u L => simp at hL;subst u; exact ⟨L,rfl⟩
  have hh' := hs.pieces.1.pieces (P:=[i]) (Q:=L)
  have h' := hh'.2.half (List.nodup_cons.mp (List.nodup_append.mp hn).1).2
  rw [hitsAppend,show i::L=[i]++L by rfl,hitsAppend] at hl
  simp [hits,h₁,h₂,hz] at hl
  simp [hits] at h'
  simp at hh
  omega


theorem fromLeft (hd : Denied A (k::F) (P++i::Q))
    (hs : Scattered A (P++i::Q)) (hn : (P++i::Q).Nodup)
    (hh : P.length+2=k) (hk : k%2=1) (hm : 4≤k)
    (hb : GapBlocked A B k (P++i::Q)) (hy : B i) :
    hits A P+1<k/2 := by
  have hp : P≠[] := by intro h;subst P;simp at hh;omega
  have h := hd [] k F rfl [] P (i::Q) rfl rfl hh
  have h₁ := List.head?_eq_some_head hp
  have h₂ := List.getLast?_eq_some_getLast hp
  apply Nat.lt_of_not_ge
  intro ht
  obtain ⟨z,L,hL,hz⟩ := leadingFirst hh hk hm hs.pieces.1 (List.nodup_append.mp hn).1
    h₁ h₂ (h _ (.inl h₁)) (h _ (.inr h₂)) ht
  rw [hL] at hh hb
  exact hb [P.head hp] ((z::L)++[i]) Q (by simp) (by simp at hh ⊢;omega)
    z i rfl (List.getLast?_concat ..) ⟨hz,hy⟩

theorem fromRight (hd : Denied A (k::F) (P++Q))
    (hs : Scattered A (P++Q)) (hn : (P++Q).Nodup)
    (hh : P.length+2=k) (hk : k%2=1) (hm : 4≤k)
    (hb : GapBlocked B A k (i::(P++Q))) (hy : B i) :
    hits A P+1<k/2 := by
  have hp : P≠[] := by intro h;subst P;simp at hh;omega
  have h := hd [] k F rfl [] P Q rfl rfl hh
  have h₁ := List.head?_eq_some_head hp
  have h₂ := List.getLast?_eq_some_getLast hp
  apply Nat.lt_of_not_ge
  intro ht
  obtain ⟨z,L,hL,hz⟩ := leadingLast hh hk hm hs.pieces.1 (List.nodup_append.mp hn).1
    h₁ h₂ (h _ (.inl h₁)) (h _ (.inr h₂)) ht
  rw [hL] at hh hb
  exact hb [] ((i::L)++[z]) (P.getLast hp::Q) (by simp) (by simp at hh ⊢;omega)
    i z rfl (List.getLast?_concat ..) ⟨hy,hz⟩


structure JointTest (A B : VSet n) (F : List Nat) (P : WalkList n) : Prop where
  exactA : Denied A F P
  exactB : Denied B F P
  spreadA : Scattered A P
  spreadB : Scattered B P
  nodup : P.Nodup
  sized : atLeastFour F
  length : P.length+2=F.sum
  left : ∀ k ∈ F, GapBlocked A B k P
  right : ∀ k ∈ F, GapBlocked B A k P

theorem JointTest.after (h : JointTest A B (k::F) (P++Q))
    (hp : P.length=k) : JointTest A B F Q := by
  have hl := h.length
  rw [List.length_append,List.sum_cons] at hl
  exact ⟨h.exactA.next hp,h.exactB.next hp,h.spreadA.pieces.2,h.spreadB.pieces.2,
    (List.nodup_append.mp h.nodup).2.1,fun _ h' => h.sized _ (List.mem_cons_of_mem _ h'),
    by omega,fun _ h' => (h.left _ (List.mem_cons_of_mem _ h')).right,
    fun _ h' => (h.right _ (List.mem_cons_of_mem _ h')).right⟩

theorem JointTest.junction (h : JointTest A B (k::m::F) (P++(i::j::Q)))
    (hl : P.length+2=k) (hk : k%2=1) (hm : m%2=1) :
    hits B [i,j] + hits A P + 1 ≤ k/2 + LeadingLoss A m Q := by
  have hh : JointTest A B (m::F) Q :=
    JointTest.after (P:=P++[i,j]) (by simpa using h) (by simp;omega)
  have hb := h.spreadB.pieces.2.pieces (P:=[i,j]) (Q:=Q)
  have ht := h.sized k (by simp)
  have h₁ := h.exactA.inside hl h.spreadA.pieces.1 (List.nodup_append.mp h.nodup).1 ht
  have h₂ := hb.1.half (List.nodup_append.mp (show ([i,j]++Q).Nodup from
    (List.nodup_append.mp h.nodup).2.1)).1
  simp only [List.length_cons,List.length_nil] at h₂
  by_cases hi : B i
  · have := fromLeft h.exactA h.spreadA h.nodup hl hk ht (h.left k (by simp)) hi
    omega
  by_cases hj : B j
  · have ht' := hh.sized m (by simp)
    have hL := hh.length
    rw [List.sum_cons] at hL
    obtain ⟨U,V,rfl,hU⟩ := splitAtNumber (P:=Q) (k:=m-2) (by omega)
    have hu : (U++V).take (m-2)=U := by rw [←hU,List.take_left]
    have hw := (h.right m (by simp)).right.right (P:=[i]) (Q:=j::(U++V))
    have := fromRight hh.exactA hh.spreadA hh.nodup (by omega) hm ht' hw hj
    rw [LeadingLoss,hu]
    omega
  rw [show hits B [i,j] = 0 by simp [hits,hi,hj]]
  omega


inductive OddFront : List Nat → Nat → Prop where
  | zero (F : List Nat) : OddFront F 0
  | more {F : List Nat} {k q : Nat} : k%2=1 → OddFront F q → OddFront (k::F) (q+1)

theorem OddFront.positive (h : OddFront F (q+1)) :
    ∃ k J, F=k::J ∧ k%2=1 ∧ OddFront J q := by
  cases h with
  | more hk hJ => exact ⟨_,_,rfl,hk,hJ⟩

theorem testCut {P : WalkList n} (h : JointTest A B (k::F) P)
    (hk : k%2=1) :
    hits A P+evenCount (k::F)+1+LeadingLoss A k P ≤ matchingBudget (k::F) := by
  have hs := h.sized k (by simp)
  have hl := h.length
  rw [List.sum_cons] at hl
  obtain ⟨L,R,rfl,hh,hR,hL,ht⟩ := h.exactA.split h.spreadA h.nodup hs hl
  rw [LeadingLoss,show (L++R).take (k-2)=L by
    rw [show k-2=L.length by omega,List.take_left],hitsAppend,evenCount,matchingBudget]
  by_cases hf : F=[]
  · subst F
    have : R=[] := List.eq_nil_of_length_eq_zero (by simpa using hR)
    simp [this,evenCount,matchingBudget,hits]
    simp [hits] at hL
    omega
  have hh' : atLeastFour F := fun _ h' => h.sized _ (List.mem_cons_of_mem _ h')
  obtain ⟨U,V,rfl,_,hu,hv,hx,hy,hz⟩ := ht hf hh'
  have := hv.cap hx hy hh' hz
  rw [hitsAppend]
  omega

theorem JointTest.weighted {P : WalkList n} {q k : Nat} {F : List Nat} (h : JointTest A B (k::F) P)
    (hk : k%2=1) (hf : OddFront F q) :
    2*hits A P+hits B P+3*(evenCount (k::F)+1)+q+LeadingLoss A k P ≤
      3*matchingBudget (k::F) := by
  cases q with
  | zero =>
    have := testCut h hk
    have := h.exactB.cap h.spreadB h.nodup h.sized h.length
    omega
  | succ q =>
    obtain ⟨m,J,rfl,hm,hf'⟩ := hf.positive
    have hl := h.length
    simp only [List.sum_cons] at hl
    have h₀ := h.sized m (by simp)
    have h₁ := h.sized k (by simp)
    obtain ⟨L,R,rfl,hL⟩ := splitAtNumber (P:=P) (k:=k-2) (by omega)
    rw [List.length_append] at hl
    obtain ⟨i,j,Q,rfl⟩ : ∃ i j Q, R=i::j::Q := by
      cases R with
      | nil => simp at hl;omega
      | cons i R =>
        cases R with
        | nil => simp at hl;omega
        | cons j Q => exact ⟨_,_,_,rfl⟩
    have h' : JointTest A B (m::J) Q :=
      JointTest.after (P:=L++[i,j]) (by simpa using h) (by simp;omega)
    have h₂ := h'.weighted hm hf'
    have h₃ := h.junction (by omega) hk hm
    have h₄ := h.exactB.inside (P:=L) (by omega) h.spreadB.pieces.1 (List.nodup_append.mp h.nodup).1 h₁
    have h₅ := h.exactA.inside (P:=L) (by omega) h.spreadA.pieces.1 (List.nodup_append.mp h.nodup).1 h₁
    have h₆ := (h.spreadA.pieces.2.pieces (P:=[i,j]) (Q:=Q)).1.half
      (List.nodup_append.mp (show ([i,j]++Q).Nodup from (List.nodup_append.mp h.nodup).2.1)).1
    simp only [List.length_cons,List.length_nil] at h₆
    rw [LeadingLoss,show (L++i::j::Q).take (k-2)=L by rw [←hL,List.take_left],
      show i::j::Q=[i,j]++Q by rfl,hitsAppend,hitsAppend,hitsAppend B,hitsAppend B,evenCount,matchingBudget]
    omega
termination_by q


theorem turnOdds (F : List Nat) :
    ∃ J, F.Perm J ∧ OddFront J (oddCount F) := by
  induction F with
  | nil => exact ⟨_,.refl _,.zero _⟩
  | cons k F ih =>
    obtain ⟨J,hj,ho⟩ := ih
    by_cases he : k%2=1
    · rw [oddCount,he,Nat.add_comm]
      exact ⟨_,hj.cons _,.more he ho⟩
    rw [oddCount,show k%2=0 by omega,Nat.zero_add]
    refine ⟨J++[k],(hj.cons _).trans (List.perm_append_comm (l₁:=[k])),?_⟩
    clear hj he
    generalize oddCount F = r at ho ⊢
    induction ho with
    | zero => exact .zero _
    | more ha _ ih => exact .more ha ih

end
end MixedForest
