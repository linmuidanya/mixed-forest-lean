import MixedForest.GapEdges

/-! # Choosing genuine gap edges and their entrance hubs -/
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


variable {s : Nat}

theorem bestEnd (_ha : apart A B) (hi : B i) (hj : B j) (he : adj G i j) :
    ∃ P x, pathOn G B P ∧ P.length=2 ∧ P.getLast?=some x ∧
      verts P=verts [i,j] ∧
      card (into G A i)+card (into G A j)≤2*card (into G A x) := by
  by_cases hh : card (into G A i)≤card (into G A j)
  · exact ⟨_,j,path2 hi hj he,rfl,rfl,rfl,by omega⟩
  exact ⟨_,i,path2 hj hi (adjSym he),rfl,rfl,
    by funext a;apply propext;simp [verts,or_comm],by omega⟩

theorem evenGapEntrance (ha : apart A B) (hp : GapMatching G B s)
    (hs : 0<s) (hh : holes G A B<2*card A) :
    ∃ P x i, pathOn G B P ∧ P.length=2 ∧ P.getLast?=some x ∧ A i ∧ adj G x i := by
  obtain ⟨D,f,hD,hi,hf,_⟩ := hp.pairs
  obtain ⟨v,hv⟩ := cardPos (show 0<card D by omega)
  have hj := hf v hv
  have hw : without B v (f v) := ⟨hj.1,(adjNe hj.2.2).symm⟩
  have hb : apart B A := fun i hi ha' => ha i ha' hi
  have h₁ := holesStep G hb (hi _ hv)
  have h₂ := holesStep G (B:=A) (fun _ h => hb _ h.1) hw
  rw [holesFlip G B A] at h₁
  obtain ⟨P,x,hP,hl,hx,_,hm⟩ := bestEnd ha (hi _ hv) hj.1 hj.2.2
  obtain ⟨i,hu,he⟩ := cardPos (show 0<card (into G A x) by omega)
  exact ⟨_,_,i,hP,hl,hx,hu,he⟩

theorem twoGapEntrance (ha : apart A B) (hp : GapMatching G B s)
    (hs : 2≤s) (hh : holes G A B<2*card A) :
    ∃ P Q x y, pathOn G B P ∧ P.length=2 ∧ P.getLast?=some x ∧
      pathOn G B Q ∧ Q.length=2 ∧ Q.head?=some y ∧ apart (verts P) (verts Q) ∧
      card A<card (into G A x)+card (into G A y) := by
  obtain ⟨D,f,hD,hi,hf,hd⟩ := hp.pairs
  obtain ⟨i,j,h₁,h₂,hij⟩ := twoVerts (show 2≤card D by omega)
  obtain ⟨h₃,h₄,h₅⟩ := hf _ h₁
  obtain ⟨h₆,h₇,h₈⟩ := hf _ h₂
  obtain ⟨P,x,hP,hl,hx,he,hp⟩ := bestEnd ha (hi _ h₁) h₃ h₅
  obtain ⟨Q,y,hQ,hm,hy,he',hq⟩ := bestEnd ha (hi _ h₂) h₆ h₈
  have hji : j≠f i := fun h => h₄ (h ▸ h₂)
  have hif : i≠f j := fun h => h₇ (h ▸ h₁)
  have hff : f i ≠ f j := fun h => hij (hd _ _ h₁ h₂ h)
  refine ⟨P,Q.reverse,x,y,hP,hl,hx,pathReverse hQ,by simpa,List.head?_reverse.trans hy,?_,?_⟩
  · intro z h₀ h'
    have h' : verts Q z := List.mem_reverse.mp h'
    rw [he] at h₀;rw [he'] at h'
    simp [verts] at h₀ h'
    grind
  have hb : apart B A := fun i hi ha' => ha i ha' hi
  have hj : without B i (f i) := ⟨h₃,(adjNe h₅).symm⟩
  have hu : without (without B i) (f i) j := ⟨⟨hi _ h₂,hij.symm⟩,hji⟩
  have hv : without (without (without B i) (f i)) j (f j) :=
    ⟨⟨⟨h₆,hif.symm⟩,hff.symm⟩,(adjNe h₈).symm⟩
  have ha₁ := holesStep G hb (hi _ h₁)
  have ha₂ := holesStep G (B:=A) (fun _ h => hb _ h.1) hj
  have ha₃ := holesStep G (B:=A) (fun _ h => hb _ h.1.1) hu
  have ha₄ := holesStep G (B:=A) (fun _ h => hb _ h.1.1.1) hv
  rw [holesFlip G B A] at ha₁
  omega

theorem selectJoint (hk : 2≤card A) (hh : card A<card (into G A x)+card (into G A y))
    (k : Nat) :
    ∃ i j, A i ∧ A j ∧ adj G x i ∧ adj G j y ∧ (k=0 ↔ i=j) := by
  have hm := sharedSize G A x y
  obtain ⟨i,⟨hi,hx⟩,_,hy⟩ := cardPos (show 0<card (shared G A x y) by omega)
  by_cases hz : k=0
  · exact ⟨i,i,hi,hi,hx,adjSym hy,by simp [hz]⟩
  by_cases hv : 2≤card (into G A y)
  · have := removeOneCard (show into G A y i from ⟨hi,hy⟩)
    obtain ⟨j,⟨hj,hj'⟩,hn⟩ := cardPos (show 0<card (without (into G A y) i) by omega)
    exact ⟨i,j,hi,hj,hx,adjSym hj',by simp [hz,hn.symm]⟩
  have := removeOneCard (show into G A x i from ⟨hi,hx⟩)
  obtain ⟨j,⟨hj,hj'⟩,hn⟩ := cardPos (show 0<card (without (into G A x) i) by omega)
  exact ⟨j,i,hj,hi,hj',adjSym hy,by simp [hz,hn]⟩


theorem packGapEven (ho : ∀ i∈F, i%2=1) (hi : inside A S)
    (hk : card A=matchingBudget F+k) (hm : card A+F.length≤n)
    (hp : GapMatching G (diffV S A) s) (hs : 1≤s)
    (hh : holes G A (diffV S A)<2*card A)
    (hd : ∀ j:Nat, 1≤j → j≤card A+F.length →
      holes G A (diffV S A)<((j+1)/2)*(card (diffV S A)-2+1-j)) :
    Packs G S ((2*k+2)::F) := by
  let B := diffV S A
  have ha : apart A B := cutApart _ _
  obtain ⟨P,x,i,hP,hl,hx,h₁,h₂⟩ := evenGapEntrance ha hp hs hh
  let U := diffV B (verts P)
  have hu : inside U B := diff_in _ _
  have hp' : card U=card B-2 := by
    have := cardSubtract hP.2.2.1;rw [cardList hP.2.1] at this;unfold U;omega
  rw [show 2*k+2=P.length+2*k by omega]
  apply oddAndEven (A:=A) (B:=U) ho (fun _ h h' => ha _ h (hu _ h'))
    (fun _ h => h.elim (hi _) (fun h => (hu _ h).1))
    hk hm _ (pathWiden hP (diff_in _ _)) hx _ (fun _ => ⟨i,h₁,h₂⟩)
  · intro j hj h'
    rw [hp']
    exact Nat.lt_of_le_of_lt (holesMono G ha (fun _ h => h) hu) (hd j hj h')
  intro j hj h'
  exact h'.elim (fun h => ha j h (hP.2.2.1 _ hj)) (fun h => h.2 hj)

theorem packGapOdd (ho : ∀ i∈F, i%2=1) (hi : inside A S)
    (hk : card A=matchingBudget F+k+1) (hm : card A+F.length≤n)
    (hp : GapMatching G (diffV S A) s) (hs : 2≤s) (ha' : 2≤card A)
    (hh : holes G A (diffV S A)<2*card A)
    (hd : ∀ j:Nat, 1≤j → j≤matchingBudget F+F.length+k →
      holes G A (diffV S A)<((j+1)/2)*(card (diffV S A)-4+1-j)) :
    Packs G S ((2*k+5)::F) := by
  let B := diffV S A
  have ha : apart A B := cutApart _ _
  obtain ⟨P,Q,x,y,hP,hl,hx,hQ,hq,hy,hd',hne⟩ := twoGapEntrance ha hp hs hh
  obtain ⟨i,j,hi',hj',h₁,h₂,he⟩ := selectJoint ha' hne k
  let V := unionV (verts P) (verts Q)
  let U := diffV B V
  have hu : inside U B := diff_in _ _
  have hv : inside V B := fun _ h => h.elim (hP.2.2.1 _) (hQ.2.2.1 _)
  have hp' : card U=card B-4 := by
    have hV := cardSubtract hv
    have hh' : card V=4 := by rw [show V=unionV (verts P) (verts Q) by rfl,
      sizeDisjoint hd',cardList hP.2.1,cardList hQ.2.1,hl,hq]
    unfold U;omega
  have hv' : apart V (unionV A U) := fun _ hx h' =>
    h'.elim (fun h => ha _ h (hv _ hx)) (fun h => h.2 hx)
  rw [show 2*k+5=P.length+2*k+1+Q.length by omega]
  apply oddBetween (A:=A) (B:=U) ho (fun _ h h' => ha _ h (hu _ h'))
    (fun _ h => h.elim (hi _) (fun h => (hu _ h).1))
    hk hm _ (pathWiden hP (diff_in _ _)) hx (pathWiden hQ (diff_in _ _)) hy
    (fun _ h => hv' _ (.inl h)) (fun _ h => hv' _ (.inr h)) hd' hi' hj' he h₁ h₂
  intro j hj h'
  rw [hp']
  exact Nat.lt_of_le_of_lt (holesMono G ha (fun _ h => h) hu) (hd j hj h')

end
end MixedForest
