import MixedForest.Starts

/-! # Deleting sparsely connected rows to obtain an exterior path -/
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

theorem boundedDegreeCount (hd : ∀ x,S x → degreeIn G S x≤d) :
    2*countIn G S≤card S*d := by
  have he := degreeCapEdges (G:=induced G S) (S:=S) (d:=d) hd
  have hi : induced (induced G S) S=induced G S := by
    funext e;apply propext;unfold induced;grind
  unfold countIn at *
  rw [hi] at he
  exact he

theorem denseRows (h : card S<countIn G S) :
    ∃ T, inside T S ∧ (∀ x,T x → 2≤card (into G T x)) ∧
      ∃ x,T x ∧ 3≤card (into G T x) := by
  obtain ⟨d,⟨T,ht,he,hc⟩,hd⟩ := natMinimum
    (fun d => ∃ T, inside T S ∧ card T<countIn G T ∧ card T=d)
    ⟨card S,S,fun _ h => h,h,rfl⟩
  refine ⟨T,ht,?_,?_⟩
  · intro x hx
    rw [intoEq G hx]
    by_cases hu : card (without T x)<countIn G (without T x)
    · have := hd _ ⟨without T x,fun i h => ht _ h.1,hu,rfl⟩
      have := removeOneCard hx
      omega
    have := eraseCount G T x
    have := removeOneCard hx
    omega
  apply Classical.byContradiction;intro hnone
  have := boundedDegreeCount (G:=G) (S:=T) (d:=2) (by
    intro x hx
    have hv : ¬3≤card (into G T x) := fun h' => hnone ⟨x,hx,h'⟩
    rw [intoEq G hx] at hv;omega)
  omega

def touchesSet (G : Graph n) (U : VSet n) : Graph n :=
  fun e => G e ∧ (U e.val.1 ∨ U e.val.2)

theorem meetsSet {X : VSet n} (h : adj (touchesSet G X) x y) :
    adj G x y ∧ (X x ∨ X y) := by
  obtain ⟨e,he,hg,hm⟩ := h
  refine ⟨⟨e,he,hg⟩,?_⟩
  rcases pairVertices he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hm <;> grind

theorem countTouches (G : Graph n) (S X : VSet n) :
    countIn G S=countIn (touchesSet G X) S + countIn G (diffV S X) := by
  apply splitSize
  · intro e;unfold induced touchesSet endsIn diffV;grind
  intro e;unfold induced touchesSet endsIn diffV;grind

theorem moreThanTwoRows (h : 3≤card S) (x y : Fin n) :
    ∃ z,S z ∧ z≠x ∧ z≠y := by
  have hz := cardAfter S (verts [x,y])
  have hi : card (verts [x,y])≤2 := by
    by_cases hh : x=y
    · subst y
      have hx : verts [x,x]=verts [x] := by funext y;apply propext;simp [verts]
      rw [hx,cardList (show [x].Nodup by simp)];simp
    rw [cardList (show [x,y].Nodup by simp [hh])];simp
  obtain ⟨z,hz',hz''⟩ := cardPos (S:=diffV S (verts [x,y])) (by omega)
  simp [verts] at hz''
  exact ⟨z,hz',hz''⟩


theorem rootedFour (h : card S<countIn (touchesSet G X) S) :
    ∃ P : WalkList n, ∃ y, pathOn G S P ∧ P.length=4 ∧ P.getLast?=some y ∧ X y := by
  let H := touchesSet G X
  obtain ⟨T,ht,hm,x,hx,h₃⟩ := denseRows h
  have hs : ∀ y,into H T x y → ∃ z,into H T y z ∧ z≠x := by
    intro y hy
    obtain ⟨u,v,hu,hv,hn⟩ := twoVerts (hm y hy.1)
    by_cases h : u=x
    · exact ⟨v,hv,fun e => hn (h.trans e.symm)⟩
    exact ⟨u,hu,h⟩
  by_cases hi : ∃ y, into H T x y ∧ ∃ z,into H T y z ∧ z≠x ∧ X z
  · obtain ⟨y,hy,z,hz,hn,hX⟩ := hi
    obtain ⟨v,hv,hvy,hvz⟩ := moreThanTwoRows h₃ y z
    exact ⟨[v,x,y,z],z,path4 (ht _ hv.1) (ht _ hx) (ht _ hy.1) (ht _ hz.1)
      (adjSym (meetsSet hv.2).1) (meetsSet hy.2).1 (meetsSet hz.2).1
      hvy hvz (Ne.symm hn),rfl,rfl,hX⟩
  have hb : ∀ y,into H T x y → X y := by
    intro y hy
    obtain ⟨z,hz,hn⟩ := hs y hy
    exact (meetsSet hz.2).2.resolve_right (fun hz' => hi ⟨y,hy,z,hz,hn,hz'⟩)
  obtain ⟨y,hy⟩ := cardPos (S:=into H T x) (Nat.lt_of_lt_of_le (by decide : 0<3) h₃)
  obtain ⟨z,hz,hn⟩ := hs y hy
  obtain ⟨v,hv,hvy,hvz⟩ := moreThanTwoRows h₃ y z
  exact ⟨[z,y,x,v],v,path4 (ht _ hz.1) (ht _ hy.1) (ht _ hx) (ht _ hv.1)
    (adjSym (meetsSet hz.2).1) (adjSym (meetsSet hy.2).1) (meetsSet hv.2).1
    hn (Ne.symm hvz) (Ne.symm hvy),rfl,rfl,hb v hv⟩


theorem separatedPair (h : card S<countIn G S) (h' : card S<countIn H S) :
    ∃ x y u v, S x ∧ S y ∧ S u ∧ S v ∧ adj G x y ∧ adj H u v ∧
      x≠u ∧ x≠v ∧ y≠u ∧ y≠v := by
  obtain ⟨T,ht,_,x,hx,h₃⟩ := denseRows h
  have he := eraseCount H S x
  have := degreeCap H S x
  obtain ⟨u,v,hu,hv,ha⟩ := someEdge (G:=H) (S:=without S x) (by omega)
  obtain ⟨y,hy,hyu,hyv⟩ := moreThanTwoRows h₃ u v
  exact ⟨x,y,u,v,ht _ hx,ht _ hy.1,hu.1,hv.1,hy.2,ha,Ne.symm hu.2,Ne.symm hv.2,hyu,hyv⟩

theorem startsTwo {H₀ : VSet n} (hi : A i) (hj : A j)
    (hi' : H₀ i) (hj' : H₀ j) (hn : i≠j)
    (hx : S x) (hy : S y) (hu : S u) (hv : S v)
    (hxy : adj G x y) (huv : adj G u v)
    (h₁ : adj G x i ∨ adj G y i) (h₂ : adj G u j ∨ adj G v j)
    (hxu : x≠u) (hxv : x≠v) (hyu : y≠u) (hyv : y≠v) : Starts G A S H₀ 0 := by
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact .two hy hx hv hu (adjSym hxy) (adjSym huv) hyv hyu hxv hxu h₁ h₂ hi hj hi' hj' hn
  · exact .two hy hx hu hv (adjSym hxy) huv hyu hyv hxu hxv h₁ h₂ hi hj hi' hj' hn
  · exact .two hx hy hv hu hxy (adjSym huv) hxv hxu hyv hyu h₁ h₂ hi hj hi' hj' hn
  exact .two hx hy hu hv hxy huv hxu hxv hyu hyv h₁ h₂ hi hj hi' hj' hn

theorem principalStarts {H₀ : VSet n} (hη : η≤1)
    (hu : inside U A) (hl : inside U H₀) (hn : card U+η=2)
    (hs : ∀ i,U i → card S<countIn (touchesSet G (fun y => adj G y i)) S) :
    Starts G A S H₀ η := by
  by_cases h : η=1
  · subst η
    obtain ⟨i,hi⟩ := cardPos (S:=U) (by omega)
    obtain ⟨P,y,hp,h4,hy,hy'⟩ := rootedFour (hs i hi)
    exact .four hp h4 hy hy' (hu _ hi) (hl _ hi)
  have : η=0 := by omega
  subst η
  obtain ⟨i,j,hi,hj,hne⟩ := twoVerts (A:=U) (by omega)
  obtain ⟨x,y,u,v,hx,hy,hu',hv,hxy,huv,hxu,hxv,hyu,hyv⟩ :=
    separatedPair (hs i hi) (hs j hj)
  exact startsTwo (hu _ hi) (hu _ hj) (hl _ hi) (hl _ hj) hne hx hy hu' hv
    (meetsSet hxy).1 (meetsSet huv).1 (meetsSet hxy).2 (meetsSet huv).2 hxu hxv hyu hyv


theorem exteriorSurplus (hb : 14≤b) (hm : m≤3*b) (he : 5*m<4*E)
    (hd : b*d<E) (hd' : 2*d≤m) : m+chooseTwo d<E := by
  have := twiceChoose d
  by_cases h : 5*d≤2*b
  · have h₁ := Nat.mul_le_mul_right d h
    rw [Nat.mul_assoc,Nat.mul_assoc] at h₁
    omega
  have h₁ := Nat.mul_le_mul_left b (show 6≤d by omega)
  rw [Nat.mul_comm b 6] at h₁
  by_cases h' : d≤b
  · have := Nat.mul_le_mul_right d h'
    omega
  have h₂ := Nat.mul_le_mul_right d (show 2*d≤3*b by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₂
  have h₃ := Nat.mul_le_mul_left b (show 12≤d by omega)
  rw [Nat.mul_comm b 12] at h₃
  omega

theorem untouchedCard (G : Graph n) (S : VSet n) (i : Fin n) :
    card (diffV S (fun y => adj G y i))=card S-card (into G S i) := by
  have hc := cardSubtract (show inside (into G S i) S from fun _ h => h.1)
  have hh : diffV S (fun y => adj G y i)=diffV S (into G S i) := by
    funext y;apply propext;unfold into diffV
    have : adj G y i ↔ adj G i y := ⟨adjSym,adjSym⟩
    grind
  rw [hh];omega

theorem strongStarts (G : Graph n) (A : VSet n) (hη : η≤1)
    (hq : 7≤q) (hb : 2*q+1≤card A+η)
    (hm : card (outside A)≤3*(card A+η-1))
    (he : 5*card (outside A)<4*countIn G (outside A))
    (hl : holes G A (outside A)<countIn G (outside A))
    (ht : holes G A (outside A)<q*(card (outside A)-4-ℓ+1)) :
    Starts G A (outside A) (earlyStrong G A ℓ) η := by
  obtain ⟨U,hu,hk,ho⟩ := firstLabels (A:=A)
    (fun i => card (outside A)-card (into G (outside A) i)) (show 2-η≤card A by omega)
  have h₁ (i) (hi : U i) :
      (card A+η-1)*(card (outside A)-card (into G (outside A) i)) ≤ holes G A (outside A) := by
    let T := plusRoot (diffV A U) i
    have hm : inside T A := by rintro _ (rfl|h); exact hu _ hi; exact h.1
    have hc : card T=card A+η-1 := by
      unfold T;rw [rootedCard (show ¬diffV A U i from fun h => h.2 hi)]
      have := cardSubtract hu;omega
    rw [←hc,Nat.mul_comm]
    refine holesFloor G (fun _ h h' => h' h) hm ?_
    rintro j (rfl|h)
    · have := cardMono (show inside (into G (outside A) j) (outside A) from fun _ h => h.1)
      omega
    have := ho i hi j h
    have := cardMono (show inside (into G (outside A) j) (outside A) from fun _ h => h.1)
    omega
  have h₂ : inside U (earlyStrong G A ℓ) := by
    intro i hi
    unfold earlyStrong
    apply Classical.byContradiction
    intro hh
    have hc := Nat.mul_le_mul_left q (Nat.le_of_not_lt hh)
    rw [← Nat.mul_assoc,Nat.mul_comm q 2] at hc
    exact Nat.not_le_of_gt ht (Nat.le_trans hc (Nat.le_trans
      (Nat.mul_le_mul_right _ (show 2*q≤card A+η-1 by omega)) (h₁ i hi)))
  apply principalStarts hη hu h₂ (by omega)
  intro i hi
  have hstrong := h₂ i hi
  unfold earlyStrong at hstrong
  have hm' : 1≤card (outside A) := by
    by_cases h : card (outside A)=0
    · have := emptyCount G h;omega
    omega
  have hs := exteriorSurplus (show 14≤card A+η-1 by omega) hm he
    (Nat.lt_of_le_of_lt (h₁ i hi) hl) (by omega)
  have heq := countTouches G (outside A) (fun y => adj G y i)
  have hc := countCap G (diffV (outside A) (fun y => adj G y i))
  rw [untouchedCard] at hc
  omega

end
end MixedForest
