import MixedForest.FiniteCorridor

/-! # The cost of every exterior vertex three places below the order -/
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


/-- The active vertices are the exterior vertices with an internal contact. -/
def active (G : Graph n) (S : VSet n) : VSet n := fun x => ¬S x ∧ hasRoot G S x

def OneNeighbor (G : Graph n) (A : VSet n) :=
  ∀ x y z, A x → A y → A z → adj G x y → adj G x z → y=z

def Shallow (G : Graph n) (S : VSet n) :=
  ∀ x y z, active G S x → ¬S y → ¬S z → adj G x y → adj G y z → z=x

theorem Shallow.matching (h : Shallow G S) : OneNeighbor G (active G S) :=
  fun _ _ _ hx hy hz he hf => (h _ _ _ hy hx.1 hz.1 (adjSym he) hf).symm

theorem ShortWindow.shallow (h : ShortWindow c F q b η 𝒯 G C)
    (ht : C.length+3=F.sum) : Shallow G (verts C) := by
  intro x y z hx hy hz he hf
  apply Classical.byContradiction;intro hn
  have hp := path3 (S:=outside (verts C)) hx.1 hy hz he hf (Ne.symm hn)
  have hs := cycleAppend h.best.1 hx.2 (k:=3) (y:=z) ⟨_,hp,rfl,rfl,rfl⟩
  obtain ⟨P,hP,hl⟩ := hs
  have := (noStringOf h.mixed h.avoids).short (by omega) h.repr.2.1 hP
  omega

theorem Shallow.parent (h : Shallow G S) (hc : connected G T) (hi : inside S T)
    (hn : 0<card S) (hx : T x) (ho : ¬S x) (ha : ¬active G S x) :
    ∃ i, active G S i ∧ adj G i x := by
  let U := fun v => S v ∨ active G S v ∨ ∃ i, active G S i ∧ adj G i v
  obtain ⟨z,hz⟩ := cardPos hn
  have hs : inside T U := by
    refine propagate hc (hi _ hz) (T:=U) (.inl hz) ?_
    intro i j hu _ _ he
    by_cases hj : S j
    · exact .inl hj
    rcases hu with hu|hu|⟨a,hv,hh⟩
    · exact .inr (.inl ⟨hj,i,hu,adjSym he⟩)
    · exact .inr (.inr ⟨i,hu,he⟩)
    by_cases h' : S i
    · exact .inr (.inl ⟨hj,i,h',adjSym he⟩)
    rw [h a i j hv h' hj hh he]
    exact .inr (.inl hv)
  exact ((hs x hx).resolve_left ho).resolve_left ha

theorem Shallow.drop (h : Shallow G S) (hc : connected G T) (hi : inside S T)
    (hn : 0<card S) (hs : inside (active G S) T) :
    countIn G T + card S + card (active G S) ≤
      countIn G S + contacts G (active G S) S + countIn G (active G S)+card T := by
  let U := unionV S (active G S)
  let L := diffV T U
  have ht : inside U T := fun v h => h.elim (hi _) (hs _)
  have hd : apart S (active G S) := fun _ hi hu => hu.1 hi
  have he : card U=card S+card (active G S) := sizeDisjoint hd
  have hh := cardSubtract ht
  have hm : inside L T := diff_in _ _
  have h₁ := lowCharge (G:=G) (k:=1) hm (by
    intro x hx
    have hv : ¬S x := fun h' => hx.2 (.inl h')
    have hl : ¬active G S x := fun h' => hx.2 (.inr h')
    obtain ⟨i,ha,hi'⟩ := h.parent hc hi hn hx.1 hv hl
    have hg : inside (into G T x) (verts [i]) := by
      intro y hy
      have hy' : ¬S y := fun h' => hl ⟨hv,y,h',hy.2⟩
      exact List.mem_singleton.mpr (h i x y ha hv hy' hi' hy.2)
    rw [←intoEq G hx.1]
    exact Nat.le_trans (cardMono hg) (by rw [cardList (by simp)];simp))
  rw [show diffV T L=U from by
    funext v;apply propext;change (T v ∧ ¬(T v ∧ ¬U v)) ↔ U v
    have := ht v;grind] at h₁
  have h₂ := splitRect G (show inside S U from fun _ hx => .inl hx)
  rw [show diffV U S=active G S from by
    funext v;apply propext;change ((S v ∨ active G S v) ∧ ¬S v) ↔ active G S v
    have := hd v;grind,contacts_comm] at h₂
  change card U+card L=card T at hh
  omega


theorem activeInside (hi : internalRep c 𝒯 G) (hs : S∈𝒯) (hx : inside A S) :
    inside (active G A) S := by
  rintro i ⟨_,j,hj,he⟩
  exact partSealed hi hs (hx j hj) (adjSym he)

theorem ShortWindow.account (h : ShortWindow c F q b η 𝒯 G C)
    (ht : C.length+3=F.sum) :
    UsesColors c + C.length + card (active G (verts C)) ≤
      countIn G (verts C)+contacts G (active G (verts C)) (verts C)+
      countIn G (active G (verts C))+n := by
  obtain ⟨S,hs,hc⟩ := partContains h.repr (cycleVertexTwoConnected h.best.1).2.1
  have hp : cycleOn G S C := ⟨h.best.1.1,h.best.1.2.1,hc,h.best.1.2.2.2⟩
  have ha := (noStringOf h.mixed h.avoids).offPart (by omega) h.repr hs h.tight
    (dcOpen hp).1 (d:=2) (by omega) (by omega)
  have hb := (h.shallow ht).drop (h.repr.2.2.1 S hs) hc
    (by rw [cardList hp.2.1];have := hp.1;omega) (activeInside h.repr hs hc)
  rw [cardList hp.2.1] at hb
  have := cardLe S
  omega

theorem activeSpace (G : Graph n) (S : VSet n) : card S + card (active G S) ≤ n := by
  have := cardMono (show inside (active G S) (outside S) from fun _ hx => hx.1)
  have := cardOutside S
  omega

theorem matchedEdgeCount (h : OneNeighbor G A) (hx : A x) (hy : A y)
    (he : adj G x y) :
    countIn G A=countIn G (without (without A x) y)+1 := by
  have hy' : without A x y := ⟨hy,(adjNe he).symm⟩
  have ha : degreeIn G A x=1 := by
    rw [←intoEq G hx]
    have hu : into G A x=verts [y] := by
      funext i
      apply propext
      exact ⟨fun hi => List.mem_singleton.mpr (h x i y hx hi.1 hy hi.2 he),
        fun hi => by rw [List.mem_singleton.mp hi]; exact ⟨hy,he⟩⟩
    rw [hu,cardList (by simp)];rfl
  have hb : degreeIn G (without A x) y=0 := by
    rw [←intoEq G hy']
    by_cases h' : 0<card (into G (without A x) y)
    · obtain ⟨i,hi⟩ := cardPos h'
      exact (hi.1.2 (h y i x hy hi.1.1 hx hi.2 (adjSym he))).elim
    omega
  rw [eraseCount G A x,eraseCount G (without A x) y,hb,ha,Nat.add_zero]

theorem matchPrice {A : VSet n} (h : OneNeighbor G A) (ha : apart A B)
    (hs : ∀ x, A x → 2*card (into G B x)≤k)
    (he : ∀ x y, A x → A y → adj G x y →
      card (into G B x)+card (into G B y)+1≤k) :
    2*(contacts G A B+countIn G A)≤k*card A := by
  by_cases hh : noCross G A A
  · have hg := contactsMax (G:=G) ha (k:=k/2) (by intro v hv;have := hs v hv;omega)
    have ht := Nat.mul_le_mul_right (card A) (show 2*(k/2)≤k by omega)
    rw [Nat.mul_assoc] at ht
    rw [hh.insideZero]
    omega
  unfold noCross at hh
  simp only [Classical.not_forall,not_not] at hh
  obtain ⟨x,y,hx,hy,hxy⟩ := hh
  have hy' : without A x y := ⟨hy,(adjNe hxy).symm⟩
  have hi : inside (without (without A x) y) A := fun _ hi => hi.1.1
  have ha' : apart (without A x) B := fun _ hi => ha _ hi.1
  have hz := removeOneCard hx
  have hz' := removeOneCard hy'
  have ht := matchPrice (A:=without (without A x) y)
    (fun i j l hi' hj hl => h _ _ _ (hi i hi') (hi j hj) (hi l hl))
    (fun _ hi' => ha _ (hi _ hi')) (fun _ hi' => hs _ (hi _ hi'))
    (fun _ _ hi' hj => he _ _ (hi _ hi') (hi _ hj))
  specialize he x y hx hy hxy
  rw [matchedEdgeCount h hx hy hxy,contacts_step G ha hx,contacts_step G ha' hy',
    ←hz,←hz',Nat.mul_succ,Nat.mul_succ]
  omega
termination_by card A
decreasing_by omega

end
end MixedForest
