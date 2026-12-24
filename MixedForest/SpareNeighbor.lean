import MixedForest.LowPrice

/-! # Protecting low-degree hubs before making either seed -/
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

structure Easy (c : Coloring n) (F : List Nat) (q b η : Nat) (G : Graph n)
    (A : VSet n) (i : Fin n) (p : Nat) : Prop extends NoPairCase c F q b η where
  fewer : evenCount F≤2
  full : rep c G
  labels : card A=b
  low : LowRows q b η (n-b-4) (advance n q b η) (countIn G (outside A)) (holes G A (outside A))
  chosen : A i
  count : card (into G (outside A) i)=p
  least : ∀ j, A j → p≤card (into G (outside A) j)
  upper : ∀ y,outside A y → degreeIn G (outside A) y≤p

namespace Easy
variable (h : Easy c F q b η G A i p)
include h

theorem width : card (outside A)=n-b-4+4 := by
  have := h.labels;have := cardOutside A;have := h.params;omega

theorem atI :
    holes G (without A i) (outside A)+card (outside A)=holes G A (outside A)+p := by
  rw [←holesStep G (fun x hx h => h hx) h.chosen,h.count]

theorem separated (hp : p≤6) (hj : A j) (hn : j≠i) :
    7≤card (into G (outside A) j) := by
  have := holesBound G (show apart (without A i) (outside A) from fun _ h hh => hh h.1)
    (show without A i j from ⟨hj,hn⟩)
  have := h.atI;have := h.width;have := h.low.base;omega

theorem two :
    2≤p ∧ (p=2 → η=0 ∧ holes G (without A i) (outside A)=0 ∧
      countIn G (outside A)=card (outside A)) := by
  have hm := h.width;have hh := h.atI
  have he := boundedDegreeCount h.upper
  rw [hm] at he
  have := h.low.second (p:=p) (by omega) he
  grind

theorem protect (hp : p≤6) (hx : inside X (into G (outside A) i))
    (hc : Changed G A R)
    (hX : 2≤card (into R X i)) (hy : inside Y (diffV (outside A) X))
    (K : VSet n) (hk : inside K Y) (h4 : card K=4) :
    ∀ j,A j → 2≤card (into R (diffV (outside A) K) j) := by
  intro j hj
  by_cases hji : j=i
  · subst j
    apply Nat.le_trans hX
    apply cardMono
    rintro y ⟨hy',ha⟩
    exact ⟨⟨(hx y hy').1,fun h' => (hy _ (hk _ h')).2 hy'⟩,ha⟩
  have := h.separated hp hj hji
  have := hc.fromHub _ (fun _ h => h) j hj
  have := intoCut R (outside A) K j
  omega

theorem equality (hp : p=2) : False := by
  obtain ⟨hη,hD,hE⟩ := h.two.2 hp
  let X := into G (outside A) i
  let Y := diffV (outside A) X
  have hx : inside X (outside A) := fun _ h => h.1
  have hy : inside Y (outside A) := diff_in _ _
  have he : 5≤countIn G Y := by
    have := eraseMany (G:=G) (d:=p) hx (fun y hy => h.upper y (hx y hy))
    have hc : card X=p := h.count
    change countIn G (outside A)≤countIn G Y+card X*p at this
    rw [hc,hp] at this
    have := h.low.base;have := h.width;omega
  obtain ⟨x,y,hx',hy',he'⟩ := someEdge (G:=G) (S:=Y) (by omega)
  have hi : inside (verts [x,y]) Y := by simp [inside,verts];grind
  have hn : card (verts [x,y])=2 := cardList (show [x,y].Nodup by simp [adjNe he'])
  have ht := eraseMany (G:=G) (d:=p) hi (fun z hz => Nat.le_trans
    (degreeMono hy (fun _ h _ => h) _) (h.upper z (hy z (hi z hz))))
  rw [hn,hp] at ht
  obtain ⟨u,v,hu,hv,hv'⟩ := someEdge (G:=G) (S:=diffV Y (verts [x,y])) (by omega)
  have good (y) (hy : Y y) : 2≤card (into G A y) := by
    have h0 := holesBound G
      (show apart (outside A) (without A i) from fun _ h hh => h hh.1) hy.1
    rw [holesFlip,hD] at h0
    have := removeOneCard h.chosen
    have := cardMono (show inside (into G (without A i) y) (into G A y)
      from fun _ h => ⟨h.1.1,h.2⟩)
    have := h.low.base;have := h.labels;omega
  have hts : Starts G A Y (allV n) η := by
    rw [hη]
    exact edgeStarts hx' hy' hu.1 hv.1 he' hv'
      (fun e => hu.2 (by simp [verts,e])) (fun e => hv.2 (by simp [verts,e]))
      (fun e => hu.2 (by simp [verts,e])) (fun e => hv.2 (by simp [verts,e]))
      (good y hy') (good v hv.1)
  have hxx : into G X i=X := by
    funext z;apply propext;unfold X into;grind
  exact lowSeedFinish h.toNoPairCase h.fewer h.full h.labels h.low (sameRep _ _) hy hts
    (h.protect (by omega) (fun _ h => h) (sameRep _ _)
      (by rw [hxx];exact h.count ▸ Nat.le_of_eq hp.symm) (fun _ h => h))

def dimRows (G : Graph n) (A : VSet n) : VSet n :=
  diffV (outside A) (enabled G A)

theorem dull : (b-2)*card (dimRows G A)≤holes G A (outside A) ∧
    (b-3)*card (dimRows G A)+(n-b-4+4)≤holes G A (outside A)+p := by
  have hb := h.low.base; have hl := h.labels
  have hi : inside (dimRows G A) (outside A) := diff_in _ _
  constructor
  · rw [holesFlip]
    apply holesFloor G (fun _ h h' => h h') hi
    intro x hx
    have : ¬3≤card (into G A x) := hx.2
    omega
  rw [←h.width,←h.atI,holesFlip G (without A i)]
  apply Nat.add_le_add_right
  apply holesFloor G (fun _ h h' => h h'.1) hi
  intro x hx
  have : ¬3≤card (into G A x) := hx.2
  have := cardMono (show inside (into G (without A i) x) (into G A x)
    from fun _ h => ⟨h.1.1,h.2⟩)
  have := removeOneCard h.chosen
  omega

theorem protectThree (hp : 3≤p) (hp' : p≤6) : False := by
  obtain ⟨X,hX,h3⟩ := smallerSet (A:=into G (outside A) i) (k:=3)
    (by have := h.count;omega)
  let T := diffV (outside A) X
  let Y := diffV T (dimRows G A)
  have hX' : inside X (outside A) := fun _ h => (hX _ h).1
  have ht : inside T (outside A) := diff_in _ _
  have hi : inside Y (outside A) := fun _ h => h.1.1
  have hy : inside Y (enabled G A) :=
    fun _ h => Classical.byContradiction (fun he => h.2 ⟨h.1.1,he⟩)
  have hL := h.low
  have := hL.base
  have := h.width
  have := hL.enough h.dull.1
  have hc : 5≤card Y := by
    have : card X+card T=card (outside A) := cardSubtract hX'
    have : card T≤card Y+card (dimRows G A) := cardAfter T _
    omega
  have hh : 2+η≤countIn G Y := by
    have hx₀ := eraseMany hX' (G:=G) (d:=p) (fun x hx => h.upper x (hX' x hx))
    let U := fun x => T x ∧ dimRows G A x
    have hj : inside U T := fun _ h => h.1
    have hu := eraseMany hj (G:=G) (d:=p) (fun x hx =>
      Nat.le_trans (degreeMono ht (fun _ h _ => h) _) (h.upper x (ht x hx.1)))
    have : card U≤card (dimRows G A) := cardMono (fun _ h => h.2)
    have hU := Nat.mul_le_mul_right p this
    have hd : diffV T U=Y := by funext x;apply propext;unfold Y U diffV;grind
    rw [hd] at hu
    change countIn G (outside A)≤countIn G T+card X*p at hx₀
    rw [h3] at hx₀
    have hl := hL.rare hp' h.dull.2
    rw [Nat.add_mul] at hl
    omega
  obtain ⟨R,hr,hS,hch⟩ := enabledStarts h.full hi hy (by omega) hc hh
  have hxx : into G X i=X := by
    funext z;apply propext
    exact ⟨fun h => h.1,fun hz => ⟨hz,(hX z hz).2⟩⟩
  have hp₀ := hch.fromHub X hX' i h.chosen
  rw [hxx,h3] at hp₀
  exact lowSeedFinish h.toNoPairCase h.fewer hr h.labels h.low hch hi hS
    (h.protect hp' hX hch (by omega) (fun _ h => h.1))


theorem safe (hp : 7≤p) : False := by
  let X := dimRows G A
  let Y := diffV (outside A) X
  have hx : inside X (outside A) := diff_in _ _
  have hy : inside Y (outside A) := diff_in _ _
  have he : inside Y (enabled G A) :=
    fun _ h => Classical.byContradiction (fun ht => h.2 ⟨h.1,ht⟩)
  have hb := h.low.base
  have hc := h.width
  have hk : card X≤4 ∧ 1+η+3*card X+chooseTwo (card X)<countIn G (outside A) :=
    h.low.enough h.dull.1
  have hh : 5≤card Y := by
    have : card X+card Y=card (outside A) := cardSubtract hx
    omega
  have ht : ∃ R U, rep c R ∧ inside U (outside A) ∧
      Starts R A U (allV n) η ∧ Changed G A R := by
    by_cases he' : 2+η≤countIn G Y
    · obtain ⟨R,hr,hS,hC⟩ := enabledStarts h.full hy he (by omega) hh he'
      exact ⟨R,Y,hr,hy,hS,hC⟩
    have : ∃ i,X i ∧ 4≤card (into G Y i) := by
      apply Classical.byContradiction;intro hn
      have hp := contactsMax (G:=G) (A:=X) (B:=Y) (k:=3) (cutApart _ _)
        (by intro i hi;have : ¬4≤card (into G Y i) := fun h => hn ⟨i,hi,h⟩;omega)
      have : countIn G (outside A)=countIn G X+countIn G Y+contacts G X Y := splitRect G hx
      have := countCap G X
      omega
    obtain ⟨i,hi,hi'⟩ := this
    obtain ⟨R,hr,hS,hC⟩ := fourNeighbors h.full (by omega : η≤1) hy he (hx _ hi) hi'
    exact ⟨R,_,hr,fun _ h => h,hS,hC⟩
  obtain ⟨R,U,hr,hu,hS,hC⟩ := ht
  refine lowSeedFinish h.toNoPairCase h.fewer hr h.labels h.low hC hu hS ?_
  intro K _ h4 j hj
  have := h.least j hj
  have := hC.fromHub _ (fun _ h => h) j hj
  have := intoCut R (outside A) K j
  omega

theorem impossible : False := by
  have := h.two.1
  by_cases hp : p=2
  · exact h.equality hp
  by_cases ht : 7≤p
  · exact h.safe ht
  exact h.protectThree (by omega) (by omega)

end Easy


/-- A sparse exterior permits reoptimization over the entire vertex set of
the same representative. The coalesced prefix can change one crossing edge. -/
theorem NoPairCase.cheap (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hq : 7≤q) (hr : rep c G) (ha : card A=b)
    (hc : economical q (n-b-4) (countIn G (outside A))) : False := by
  have := h.params
  obtain ⟨B,i,p,hB,hcost,hi,hp,hl,hu⟩ := cheapHubs G A (by omega)
  have hB' := hB.trans ha
  have hh := h.cuts hr hB'
  have ht : Easy c F q b η G B i p :=
    ⟨h,he,hr,hB',⟨h.scale hq,by unfold economical at *;omega,by omega⟩,hi,hp,hl,hu⟩
  exact ht.impossible

/-- The fixed-cut packing test. Both prices refer to this cut and this
representative, and the exterior count is its actual number of edges. -/
theorem NoPairCase.packTest (h : NoPairCase c F q b η) (he : evenCount F≤2)
    (hq : 7≤q) (hr : rep c G) (ha : card A=b)
    (hf : ∀ i,A i → p≤card (into G (outside A) i))
    (hg : OuterGates q b η (n-b-4) (advance n q b η) (countIn G (outside A)) p) :
    False := by
  by_cases hx : economical q (n-b-4) (countIn G (outside A))
  · exact h.cheap he hq hr ha hx
  have := cardOutside A;have := h.params
  unfold economical at hx
  exact h.expensive he hq hr ha hf (by omega) (by omega) hg

end
end MixedForest
