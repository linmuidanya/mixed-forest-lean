import MixedForest.HolePrice

/-! # Hall families of one- and two-hub demands -/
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


/-- An index outside A contributes no demand at that end of the link. -/
def slot (G : Graph n) (A B : VSet n) (f : Fin n → Fin n) (i : Fin n) : VSet n :=
  fun y => B y ∧ (A i → adj G i y) ∧ (A (f i) → adj G (f i) y)

def distinctOn (f : Fin n → Fin n) (I : VSet n) :=
  ∀ i j, I i → I j → f i=f j → i=j

def Slotting (G : Graph n) (A B I : VSet n) (f g : Fin n → Fin n) :=
  distinctOn g I ∧ ∀ i, I i → slot G A B f i (g i)

theorem slotLoss (ha : apart A B) (hf : distinctOn f I) (hi : inside U I)
    (hh : card (hallChoices (slot G A B f) U)<card U) :
    ((card U+1)/2)*(card B+1-card U)≤holes G A B := by
  let V := hallChoices (slot G A B f) U
  have hm : card B+1-card U≤card (diffV B V) := by
    change card V<card U at hh
    have := cardAfter B V;omega
  rw [holesFlip]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
  refine holesFloor G (fun i hb ha' => ha i ha' hb) (diff_in B V) ?_
  intro y hy
  let D := diffV A (into G A y)
  have h₀ : inside (forward f (diffV U D)) D := by
    rintro _ ⟨i,hu,rfl⟩
    have hi₁ : A i → adj G i y := by
      intro hi'
      have hh : into G A y i := Classical.byContradiction fun h => hu.2 ⟨hi',h⟩
      exact adjSym hh.2
    have hj : ¬(A (f i) → adj G (f i) y) :=
      fun hj => hy.2 ⟨i,hu.1,hy.1,hi₁,hj⟩
    exact ⟨Classical.byContradiction fun h => hj (fun h' => (h h').elim),
      fun h => hj (fun _ => adjSym h.2)⟩
  have h₁ := cardMono h₀
  rw [incomingSize (fun i j hi' hj => hf i j (hi i hi'.1) (hi j hj.1))] at h₁
  have h₂ := cardAfter U D
  have h₃ := cardSubtract (show inside (into G A y) A from fun _ h => h.1)
  change card (into G A y)+card D=card A at h₃
  omega

theorem largeSlotPrice (hm : 8≤m) (hk : 3≤k) (hr : k+3≤m) :
    m+1<((k+1)/2)*(m+1-k) := by
  by_cases h : k=3
  · subst k;omega
  have h' : k*(m+1-k)≥4*(m-3) := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
    rw [ht,show k+3+t+1-k=4+t by omega,show k+3+t-3=k+t by omega,hs]
    grind
  have := Nat.mul_le_mul_right (m+1-k) (show k≤2*((k+1)/2) by omega)
  rw [Nat.mul_assoc] at this
  omega

theorem slotFill (ha : apart A B) (hf : distinctOn f I) (hm : 8≤card B)
    (hl : card I+3≤card B) (hd : holes G A B≤card B+1)
    (hz : Fin n) (h₀ : ∀ i, I i → 1≤card (slot G A B f i))
    (h₁ : ∀ i, I i → i≠hz → 2≤card (slot G A B f i)) :
    ∃ g, Slotting G A B I f g := by
  have h (U) (hi : inside U I) : card U≤card (hallChoices (slot G A B f) U) := by
    apply Nat.le_of_not_gt;intro hh
    have hv (i) (hu : U i) : card (slot G A B f i)<card U :=
      Nat.lt_of_le_of_lt (cardMono (fun _ hx => ⟨i,hu,hx⟩)) hh
    by_cases hu : 3≤card U
    · have := slotLoss ha hf hi hh
      have := largeSlotPrice (k:=card U) hm hu (by have := cardMono hi;omega)
      omega
    by_cases h' : 2≤card U
    · obtain ⟨a,b,ha',hb',hn⟩ := twoVerts h'
      by_cases h'' : a=hz
      · subst hz;have := h₁ b (hi b hb') hn.symm;have := hv b hb';omega
      have := h₁ a (hi a ha') h'';have := hv a ha';omega
    obtain ⟨a,ha⟩ := cardPos (show 0<card U by omega)
    have := h₀ a (hi a ha);have := hv a ha;omega
  obtain ⟨g,hg,hj⟩ := hallSubset hz _ I _ (Nat.le_refl _) h
  exact ⟨g,hj,hg⟩


def Weakest (G : Graph n) (A B : VSet n) (z : Fin n) :=
  A z ∧ ∀ i, A i → card (into G B z)≤card (into G B i)

theorem weakestAt (G : Graph n) (B : VSet n) (ha : 0<card A) :
    ∃ z, Weakest G A B z := by
  obtain ⟨i,hi⟩ := cardPos ha
  obtain ⟨m,⟨z,hz,rfl⟩,hm⟩ := leastIndex (fun t => ∃ z, A z ∧ card (into G B z)=t)
    ⟨_,i,hi,rfl⟩
  exact ⟨z,hz,fun j hj => Nat.le_of_not_gt fun h => hm _ h ⟨_,hj,rfl⟩⟩

theorem jointThreePrice (h : apart A B) (hx : A x) (hy : A y) (hz : A z)
    (h₁ : x≠y) (h₂ : x≠z) (h₃ : y≠z) :
    3*card B ≤ holes G A B+card (into G B x)+card (into G B y)+card (into G B z) := by
  have hy' : without A x y := ⟨hy,h₁.symm⟩
  have ha : apart (without A x) B := fun _ h' => h _ h'.1
  have hb : apart (without (without A x) y) B := fun _ h' => h _ h'.1.1
  have := holesStep G h hx
  have := holesStep G ha hy'
  have := holesBound G hb (show without (without A x) y z from ⟨⟨hz,h₂.symm⟩,h₃.symm⟩)
  omega

def shared (G : Graph n) (B : VSet n) (x y : Fin n) : VSet n :=
  fun v => into G B x v ∧ into G B y v

theorem sharedSize (G : Graph n) (B : VSet n) (x y : Fin n) :
    card (into G B x)+card (into G B y)≤card B+card (shared G B x y) := by
  have := sizeIntersect (into G B x) (into G B y)
  have := cardMono (show inside (unionV (into G B x) (into G B y)) B from
    fun _ h => h.elim And.left And.left)
  unfold shared;omega

theorem strongLink (h : apart A B) (hz : Weakest G A B z)
    (hx : A x) (hy : A y) (h₁ : x≠y) (h₂ : x≠z) (h₃ : y≠z)
    (hm : 8≤card B) (hd : holes G A B≤card B+1) :
    2≤card (shared G B x y) := by
  have := sharedSize G B x y
  have := jointThreePrice (G:=G) h hx hy hz.1 h₁ h₂ h₃
  have := hz.2 _ hx;have := hz.2 _ hy
  omega

theorem weakLink (h : apart A B) (hz : A z) (hx : A x) (hne : z≠x)
    (ha : 4≤card A) (hf : 2≤card (into G B z)) (hd : holes G A B≤card B+1) :
    ∃ y, A y ∧ y≠x ∧ y≠z ∧ 1≤card (shared G B z y) := by
  have hh : without A z x := ⟨hx,hne.symm⟩
  obtain ⟨i,j,hi,hj,hij⟩ := twoVerts (show 2≤card (without (without A z) x) by
    have := removeOneCard hz;have := removeOneCard hh;omega)
  have := jointThreePrice (G:=G) h hi.1.1 hj.1.1 hz hij hi.1.2 hj.1.2
  have := sharedSize G B z i;have := sharedSize G B z j
  by_cases hp : 1≤card (shared G B z i)
  · exact ⟨i,hi.1.1,hi.2,hi.1.2,hp⟩
  exact ⟨j,hj.1.1,hj.2,hj.1.2,by omega⟩

end
end MixedForest
