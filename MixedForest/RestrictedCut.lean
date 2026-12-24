import MixedForest.Retained

/-! # Interchanges restricted to a fixed set of cycle indices -/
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

structure RestrictedCut (G : Graph n) (X H : VSet n) (b r : Nat) : Prop where
  allowed : inside H X
  amount : card H=b
  best : ∀ B,inside B X → card B=b → countIn G (outside H)≤countIn G (outside B)
  low : ∀ i,H i → r≤card (into G (outside H) i)
  spare : ∀ y, diffV X H y → degreeIn G (outside H) y≤r

theorem restrictedExists (G : Graph n) (haX : inside A X) (ha : 1≤card A) :
    ∃ B r, RestrictedCut G X B (card A) r := by
  obtain ⟨e,⟨B,hBT,hb,he⟩,hmin⟩ := natMinimum (fun e =>
    ∃ B : VSet n,inside B X ∧ card B=card A ∧ countIn G (outside B)=e)
      ⟨_,A,haX,rfl,rfl⟩
  obtain ⟨i₀,hi₀⟩ := cardPos (S:=B) (by omega)
  obtain ⟨p,⟨i,hi,hp⟩,hl⟩ := natMinimum (fun p =>
    ∃ i,B i ∧ card (into G (outside B) i)=p) ⟨_,i₀,hi₀,rfl⟩
  refine ⟨B,p,hBT,hb,?_,fun j hj => hl _ ⟨j,hj,rfl⟩,?_⟩
  · intro U hu he';rw [he];exact hmin _ ⟨U,hu,he',rfl⟩
  intro y hY
  have hy : outside B y:=hY.2
  let T := plusRoot (without (outside B) y) i
  have hT : T i := .inl rfl
  have ht : card (outside T)=card A := by
    have := cardOutside T;have := cardOutside B
    have := removeOneCard hy
    have : card T=card (without (outside B) y)+1 :=
      rootedCard (show ¬without (outside B) y i from fun h => h.1 hi)
    omega
  have hT' : outside (outside T)=T := by funext v;apply propext;simp [outside]
  have hhT : inside (outside T) X := by
    intro j hj
    by_cases hj' : B j
    · exact hBT _ hj'
    have h : j=y := by apply Classical.byContradiction;intro h;exact hj (.inr ⟨hj',h⟩)
    exact h.symm ▸ hY.1
  have ho := hmin _ ⟨outside T,hhT,ht,rfl⟩
  rw [hT'] at ho
  have hd : card (into G T i)≤p := by
    rw [←hp]
    exact cardMono (fun y h => ⟨(h.1.resolve_left (adjNe h.2).symm).1,h.2⟩)
  rw [intoEq G hT] at hd
  have hw : without T i=without (outside B) y := by
    funext z; apply propext;unfold T plusRoot without outside;grind
  have hmh := eraseCount G T i
  rw [hw] at hmh
  have := eraseCount G (outside B) y
  omega


theorem withOmissions (ha : inside A S) (hd : ∀ i,A i → degreeIn G S i≤r) :
    countIn G S+countIn G A ≤ countIn G (diffV S A)+card A*r := by
  suffices ∀ k,card A=k → countIn G S+countIn G A ≤ countIn G (diffV S A)+card A*r from
    this _ rfl
  intro k
  induction k generalizing A with
  | zero =>
    intro he
    have : diffV S A=S := by
      funext i;apply propext
      exact ⟨fun h=>h.1,fun h=>⟨h,fun h' => by have:=removeOneCard h';omega⟩⟩
    have h := countCap G A
    rw [he] at h
    rw [this,he]
    have : chooseTwo 0=0 := rfl
    omega
  | succ k ih =>
    intro he
    obtain ⟨i,hi⟩ := cardPos (S:=A) (by omega)
    have hh := removeOneCard hi
    have hi' : diffV S (without A i) i := ⟨ha _ hi,fun h => h.2 rfl⟩
    have hv := ih (A:=without A i) (fun _ h => ha _ h.1) (fun _ h => hd _ h.1) (by omega)
    have hr := eraseCount G (diffV S (without A i)) i
    have ho : without (diffV S (without A i)) i=diffV S A := by
      funext v;apply propext;unfold without diffV;grind
    rw [ho] at hr
    have hp : apart (into G A i) (into G (diffV S (without A i)) i) :=
      fun j hj hj' => hj'.1.2 ⟨hj.1,(adjNe hj.2).symm⟩
    have hu : inside (unionV (into G A i) (into G (diffV S (without A i)) i)) (into G S i) :=
      fun j h => h.elim (fun h' => ⟨ha _ h'.1,h'.2⟩) (fun h' => ⟨h'.1.1,h'.2⟩)
    have hcost := cardMono hu
    rw [sizeDisjoint hp,intoEq G hi,intoEq G hi',intoEq G (ha _ hi)] at hcost
    have := hd i hi
    rw [←hh,Nat.succ_mul,eraseCount G A i]
    omega

end
end MixedForest
