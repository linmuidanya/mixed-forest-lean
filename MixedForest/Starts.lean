import MixedForest.LaunchHigh

/-! # Real initial paths and their prescribed first hubs -/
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

inductive Starts (G : Graph n) (A Y H₀ : VSet n) : Nat → Prop where
  | four {P : WalkList n} {y i : Fin n} : pathOn G Y P → P.length=4 →
      P.getLast?=some y → adj G y i → A i → H₀ i → Starts G A Y H₀ 1
  | two {i j x y u v : Fin n} :
      Y x → Y y → Y u → Y v → adj G x y → adj G u v →
      x≠u → x≠v → y≠u → y≠v →
      adj G y i → adj G v j → A i → A j → H₀ i → H₀ j → i≠j → Starts G A Y H₀ 0

structure Setup (G : Graph n) (A Y H₀ : VSet n) (η : Nat) (F : List Nat)
    (K B : VSet n) (m : Nat) : Prop where
  paths : Ramps G K B F m
  position : inside K Y
  used : card K=4
  heads : inside B A
  chosen : inside B H₀
  limit : card B+η≤2
  labels : card B+m+2=matchingBudget F

theorem Starts.applyOrders {H₀ : VSet n} (h : Starts G A Y H₀ η)
    (hl : F.length+η=2) (he : ∀ i∈F,4≤i ∧ i%2=0) :
    ∃ K B m, Setup G A Y H₀ η F K B m := by
  cases h with
  | @four P y i hp h₄ hy ha hi hh =>
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show F.length=1 by omega)
    have hk := he k (by simp)
    have hv := cardList hp.2.1
    have hp' : pathOn G (verts P) P := ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩
    by_cases ht : k=4
    · subst k
      exact ⟨verts P,emptyRows n,0,.done (Packs.single hp' h₄),hp.2.2.1,by omega,
        fun _ h => False.elim h,fun _ h => False.elim h,by rw [emptyRowsCard];decide,
        by rw [emptyRowsCard];decide⟩
    have hnone : Ramps G (emptyRows n) (emptyRows n) [] 0 :=
      .done ⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩
    have hR := Ramps.next (k/2-3) hnone hp' hy ha (fun h => h)
      (fun _ _ h => h)
    rw [show P.length+2*(k/2-3+1)=k by omega] at hR
    have hz : ¬emptyRows n i := fun h => h
    have hv' : unionV (verts P) (emptyRows n)=verts P := by
      funext x; apply propext; simp [unionV,emptyRows]
    rw [hv'] at hR
    refine ⟨_,_,_,hR,hp.2.2.1,by omega,?_,?_,?_,?_⟩
    · rintro _ (rfl|h);exact hi;exact False.elim h
    · rintro _ (rfl|h);exact hh;exact False.elim h
    · rw [rootedCard hz,emptyRowsCard];decide
    rw [rootedCard hz,emptyRowsCard,matchingBudget,matchingBudget];omega
  | @two i j x y u v hx hy hu hv hxy huv hxu hxv hyu hyv h₁ h₂ hi hj hei hej hn =>
    have hFF : ∃ d e,F=[d,e] := by
      cases F with
      | nil => simp at hl
      | cons d F =>
        rw [List.length_cons] at hl
        obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show F.length=1 by omega)
        exact ⟨_,_,rfl⟩
    obtain ⟨d,e,rfl⟩ := hFF
    have hd := he d (by simp);have he' := he e (by simp)
    have ha : pathOn G (verts [x,y]) [x,y] := path2 (by simp [verts]) (by simp [verts]) hxy
    have hb : pathOn G (verts [u,v]) [u,v] := path2 (by simp [verts]) (by simp [verts]) huv
    have ho : apart (verts [x,y]) (verts [u,v]) := by simp [apart,verts];grind
    have hz : ¬emptyRows n j := fun h => h
    have hz' : ¬plusRoot (emptyRows n) j i := by simp [plusRoot,emptyRows,hn]
    have hnone : Ramps G (emptyRows n) (emptyRows n) [] 0 :=
      .done ⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩
    have hR := Ramps.next (e/2-2) hnone hb rfl h₂ hz (fun _ _ h => h)
    rw [show [u,v].length+2*(e/2-2+1)=e by simp;omega,
      show unionV (verts [u,v]) (emptyRows n)=verts [u,v] by funext x;apply propext;simp [unionV,emptyRows]] at hR
    have hT := Ramps.next (d/2-2) hR ha rfl h₁ hz' ho
    rw [show [x,y].length+2*(d/2-2+1)=d by simp;omega] at hT
    refine ⟨_,_,_,hT,?_,?_,?_,?_,?_,?_⟩
    · simp only [inside,unionV,verts,List.mem_cons,List.not_mem_nil];grind
    · rw [sizeDisjoint ho,cardList ha.2.1,cardList hb.2.1];rfl
    · simp only [inside,plusRoot,emptyRows];grind
    · simp only [inside,plusRoot,emptyRows];grind
    · rw [rootedCard hz',rootedCard hz,emptyRowsCard];decide
    rw [rootedCard hz',rootedCard hz,emptyRowsCard,matchingBudget,matchingBudget,matchingBudget];omega


theorem NoPairCase.launch {H₀ : VSet n}
    (h : NoPairCase c F q b η) (he : evenCount F≤2) (hr : rep c G)
    (ha : card A=b) (hy : inside Y (outside A)) (ht : Starts G A Y H₀ η) :
    ∃ K B J L' m, inside K Y ∧ card K=4 ∧ inside B H₀ ∧ card B+η≤2 ∧
      Launch G A (diffV (outside A) K) K B J L' m q ∧ ¬copyIn G (J++L') := by
  obtain ⟨E,O,hp,he',ho,_,hO,hE⟩ := splitParity F
  have hE' : E.length+η=2 := by
    have := h.flag
    have := count_even_pos.mpr h.mixed.2.2
    have := count_components F
    have ht' := hp.length_eq
    rw [List.length_append] at ht'
    unfold soleExtra at *;split at * <;> omega
  obtain ⟨K,B,m,hS⟩ := ht.applyOrders hE' (fun i hi =>
    ⟨h.sizes i (hp.mem_iff.mpr (List.mem_append_left _ hi)),he' _ hi⟩)
  have hpar := h.params
  have hov : inside K (outside A) := fun x hx => hy x (hS.position x hx)
  have huv := hS.used
  have hc := cardSubtract hov
  have := cardOutside A
  refine ⟨K,B,O,E,m,hS.position,huv,hS.chosen,hS.limit,?_,fun hpack =>
    h.avoids (repCopy hr (permCopy (hp.trans List.perm_append_comm).symm hpack))⟩
  refine ⟨fun _ hx h => h.1 hx,?_,hS.heads,?_,hO.trans h.odds,hpar.1,?_,by omega,hS.paths⟩
  · rintro x hx (h'|h')
    · exact hov x hx h'
    exact h'.2 hx
  · intro i hi
    have := h.sizes i (hp.mem_iff.mpr (List.mem_append_right _ hi))
    have := ho _ hi
    omega
  have := hS.labels;have := h.budget;omega

theorem NoPairCase.lowStarts (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hr : rep c G) (ha : card A=b) (hy : inside Y (outside A)) (ht : Starts G A Y (allV n) η)
    (hs : b+q+7≤card (outside A))
    (hf : ∀ K, inside K Y → card K=4 →
      ∀ i, A i → 2≤card (into G (diffV (outside A) K) i))
    (hc : holes G A (outside A)+4<card (outside A)+2*(b+η-4))
    (hd : holes G A (outside A)+15≤2*card (outside A)) : False := by
  obtain ⟨K,B,J,L',m,hK,h4,_,hc',hl,hno⟩ := h.launch he hr ha hy ht
  have := cardSubtract (show inside K (outside A) from fun x hx => hy x (hK x hx))
  have := holesMono G (A:=A) (B:=outside A) (fun _ hi hh => hh hi)
    (U:=A) (fun _ hi => hi) (diff_in _ K)
  exact hno (hl.low (hf K hK h4) (by omega) (by omega) (by omega))


def earlyStrong (G : Graph n) (A : VSet n) (ℓ : Nat) (i : Fin n) :=
  2*(card (outside A)-card (into G (outside A) i))< card (outside A)-4-ℓ+1

theorem NoPairCase.highStarts (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hr : rep c G) (ha : card A=b)
    (ht : Starts G A (outside A) (earlyStrong G A ℓ) η)
    (hq : 2≤q) (hl : ℓ=min (2*q) (b-q)) (hr' : r≤t) (hc : 2*r+ℓ+3≤card (outside A))
    (hf : ∀ i,A i → t+4≤card (into G (outside A) i))
    (h₁ : holes G A (outside A)<q*(card (outside A)-4-ℓ+1))
    (h₂ : holes G A (outside A)<card (outside A)-4+(2*q-2)*r)
    (h₃ : RowTest (holes G A (outside A)) (card (outside A)-4) (b+q) (2*q) t ℓ) :
    False := by
  obtain ⟨K,B,J,L',m,hK,h4,hB,_,hj,hno⟩ := h.launch he hr ha (fun _ h => h) ht
  have hM := cardSubtract hK
  have hD := holesMono G (A:=A) (B:=outside A) (fun _ hi hh => hh hi)
    (U:=A) (fun _ hi => hi) (diff_in _ K)
  have hS : card (outside A)-4=card (diffV (outside A) K) := by omega
  rw [hS,← ha] at h₃
  rw [hS] at h₁ h₂
  apply hno
  apply hj.high hq (by omega) hr' (by omega) _ _ (Nat.lt_of_le_of_lt hD h₁)
    (Nat.lt_of_le_of_lt hD h₂) (fun j h1 h2 h3 => Nat.lt_of_le_of_lt hD (h₃ j h1 h2 h3))
  · intro i hi
    have := intoCut G (outside A) K i
    have := hf _ hi
    omega
  intro i hi
  have := hB i hi
  unfold topStrong;unfold earlyStrong at this
  have := intoCut G (outside A) K i
  omega

end
end MixedForest
