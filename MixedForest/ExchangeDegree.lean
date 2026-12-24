import MixedForest.OutsideFees

/-! # The equality correction for a cheapest exterior -/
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

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

theorem leafBound (hx : S x) (h : ∀ i,S i → degreeIn G S i≤2)
    (hx' : degreeIn G S x≤1) : countIn G S < card S := by
  suffices ∀ s,card S=s → countIn G S < card S from this _ rfl
  intro s
  induction s generalizing S x with
  | zero =>
    intro he;have := removeOneCard hx;omega
  | succ s ih =>
    intro he
    let T := without S x
    have hi : inside T S := fun _ h => h.1
    have h₀ (i) (hi' : T i) : degreeIn G T i ≤ 2 :=
      Nat.le_trans (degreeMono hi (fun _ h _ => h) i) (h i hi'.1)
    have h₁ : card S=card T+1 := (removeOneCard hx).symm
    have h₂ := eraseCount G S x
    by_cases hh : degreeIn G S x=0
    · have h₃ := boundedDegreeCount h₀
      unfold T at *;omega
    have hv := intoEq G hx
    obtain ⟨j,hj,hj'⟩ := cardPos (S:=into G S x) (by omega)
    have hne := (adjNe hj').symm
    have hd : degreeIn G T j ≤ 1 := by
      have h₃ := h j hj
      rw [eraseDegree G hx hj hne,ite_eq_left hj'] at h₃
      unfold T;omega
    have hh' := ih (show T j from ⟨hj,hne⟩) h₀ hd (by omega)
    unfold T at *;omega

theorem RestrictedCut.swapAt (h : RestrictedCut G X A b r)
    (hi : A i) (hy : diffV X A y) :
    degreeIn G (outside A) y + (if adj G i y then 1 else 0) ≤
      card (into G (outside A) i) := by
  let T := plusRoot (without (outside A) y) i
  have hT : T i := .inl rfl
  have hy' : outside A y := hy.2
  have ht : card (outside T)=b := by
    have := cardOutside T;have := cardOutside A
    have := removeOneCard hy';have := h.amount
    have : card T=card (without (outside A) y)+1 :=
      rootedCard (show ¬without (outside A) y i from fun h => h.1 hi)
    omega
  have hT' : outside (outside T)=T := by funext v;apply propext;simp [outside]
  have hhT : inside (outside T) X := by
    intro j hj
    by_cases hj' : A j
    · exact h.allowed _ hj'
    have hh : j=y := by apply Classical.byContradiction;intro h;exact hj (.inr ⟨hj',h⟩)
    exact hh.symm ▸ hy.1
  have ho := h.best (outside T) hhT ht
  rw [hT'] at ho
  have hh : inside (into G T i) (into G (outside A) i) :=
    fun u h => ⟨(h.1.resolve_left (adjNe h.2).symm).1,h.2⟩
  have hd : degreeIn G T i+(if adj G i y then 1 else 0)≤card (into G (outside A) i) := by
    rw [←intoEq G hT]
    split
    · rename_i he
      exact cardStrict hh ⟨hy',he⟩ (fun ht => (ht.1.resolve_left (adjNe he).symm).2 rfl)
    exact cardMono hh
  have hw : without T i=without (outside A) y := by
    funext j;apply propext;unfold T plusRoot without outside;grind
  have hmh := eraseCount G T i
  rw [hw] at hmh
  have := eraseCount G (outside A) y
  omega


theorem RestrictedCut.three (h : RestrictedCut G (allV n) A b r)
    (hi : A i)
    (hp : card (into G (outside A) i)=p)
    (he : holes G A (outside A)+2≤countIn G (outside A)) : 3≤p := by
  have hx := holesBound G (show apart A (outside A) from fun _ h h' => h' h) hi
  have hu (y) (hy : outside A y) : degreeIn G (outside A) y≤p :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (h.swapAt hi ⟨trivial,hy⟩) (Nat.le_of_eq hp))
  have hl := boundedDegreeCount hu
  apply Nat.le_of_not_gt; intro ht
  have hh := Nat.mul_le_mul_left (card (outside A)) (show p≤2 by omega)
  obtain ⟨y,hy,hy'⟩ := cardPos (S:=into G (outside A) i) (by
    by_cases hz : p=0
    · rw [hz,Nat.mul_zero] at hl;omega
    omega)
  have hv := h.swapAt hi (show diffV (allV n) A y from ⟨trivial,hy⟩)
  rw [ite_eq_left hy'] at hv
  have := leafBound hy (fun j hj => Nat.le_trans (hu j hj) (by omega)) (by omega)
  omega

end
end MixedForest
