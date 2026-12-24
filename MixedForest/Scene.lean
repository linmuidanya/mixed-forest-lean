import MixedForest.RestrictedCut

/-! # Two budgets on the same constrained cut -/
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

def surcharge (G R : Graph n) (S W I : VSet n) :=
  partCost R S + countIn G W + contacts G W I

def omitted (C : WalkList n) (I L : VSet n) := diffV (diffV (verts C) I) L

def coreTerms (c b p w m : Nat) :=
  let a:=p-b
  let v:=c-p-b-a
  a*m-chooseTwo (a+1)+deepAllowance v w (m-a)

structure Scene (c : Coloring n) (F : List Nat) (q b η : Nat)
    (𝒯 : Parts n) (G : Graph n) (C : WalkList n) (R : Graph n) (S W : VSet n)
    (x : Fin n) (f : Fin n → Fin n) (p d : Nat)
    (A I B : VSet n) (w : Nat) (L : VSet n) (r : Nat) : Prop extends
    Contour c F q b η 𝒯 G C R S W x f p d where
  trace : Spine G C x f A I B p w
  cut : RestrictedCut R (diffV (verts C) I) L b r

theorem Contour.selectCut (h : Contour c F q b η 𝒯 G C R S W x f p d) :
    ∃ A I B w L r, Scene c F q b η 𝒯 G C R S W x f p d A I B w L r := by
  obtain ⟨A,I,B,w,sp⟩ := h.spine
  have hh := cardSubtract sp.cost.inI
  have ht := h.lengths
  have he := sp.cost.left
  have hl := h.lower
  obtain ⟨T,hi,hT⟩ := smallerSet (A:=diffV (verts C) I) (k:=b) (by omega)
  obtain ⟨L,r,hr⟩ := restrictedExists R hi (by have := h.params;omega)
  rw [hT] at hr
  exact ⟨A,I,B,w,L,r,h,sp,hr⟩


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem indices : card (omitted C I L)=C.length-p-b := by
  have hv := h.trace.cost
  have hh := cardSubtract hv.inI
  have he := cardSubtract h.cut.allowed
  rw [h.cut.amount] at he
  have := h.lengths
  have := hv.left
  unfold omitted
  omega

theorem compare (hK : inside K (verts C)) (hi : inside I K)
    (hk : card K+b=C.length) :
    countIn R (outside L) ≤ countIn G (unionV W K)+partCost R S := by
  have hs : inside (diffV (verts C) K) (diffV (verts C) I) :=
    fun _ hh => ⟨hh.1,fun he => hh.2 (hi _ he)⟩
  have hb : card (diffV (verts C) K)=b := by
    have := cardSubtract hK
    have := h.lengths;omega
  apply Nat.le_trans (h.cut.best _ hs hb)
  have hu := h.lift.exterior (A:=diffV (verts C) K) (fun _ ht => h.onMain _ ht.1)
  have he : diffV S (diffV (verts C) K)=unionV W K := by
    rw [h.extra];funext i;apply propext;unfold diffV unionV
    have := hK i;have := h.onMain i;grind
  rwa [he] at hu

theorem first :
    countIn R (outside L)+countIn G (omitted C I L) ≤
      (C.length-p-b)*r+surcharge G R S W I := by
  let T := diffV (verts C) I
  let Z := omitted C I L
  have ha : inside Z (outside L) := fun _ ht => ht.2
  have he := withOmissions ha h.cut.spare
  have hi : diffV (outside L) Z=outside T := by
    funext i;apply propext;unfold Z omitted T diffV outside
    have := h.cut.allowed i;unfold diffV at this;grind
  have hin : inside Z S := fun _ h' => h.onMain _ h'.1.1
  rw [hi,h.lift.insideCount hin,h.indices] at he
  have hm := h.lift.exterior (A:=T) (fun _ ht => h.onMain _ ht.1)
  have ho : diffV S T=unionV W I := by
    rw [h.extra];funext i;apply propext;unfold T diffV unionV
    have := h.trace.cost.inI i;have := h.onMain i;grind
  rw [ho,countUnion G (A:=W) (B:=I) (fun i hi hj => h.separation _ hi (h.trace.cost.inI _ hj)),
    h.trace.cost.clean.insideZero] at hm
  unfold surcharge Z at *;omega

theorem second (hp : 1≤p) :
    countIn R (outside L)≤coreTerms C.length b p w (n-b)+
      surcharge G R S W (unionV I B) := by
  have ht := h.lengths;have := h.lower
  obtain ⟨K,O,T,Y,hh⟩ := h.trace.retention (a:=p-b) (k:=C.length-p-b-(p-b))
    (by omega) hp (by omega)
  obtain ⟨hi,hK,he,_⟩ := h.trace.retained hh
  have := h.trace.retainedPrice hh h.separation (h.chosen hp) (m:=n-b) (by omega)
  have := h.compare hK hi (by omega)
  simp only [coreTerms,surcharge]
  omega
end Scene



namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h


theorem targets : inside L (verts C) ∧ apart L I := by
  exact ⟨fun _ hx => (h.cut.allowed _ hx).1,fun _ hx => (h.cut.allowed _ hx).2⟩

theorem used : b*card W+(b-1)*card (outside S)+2+η+advance n q b η ≤
    countIn R (outside L)+contacts G W L := by
  have hi : inside L S := fun _ hh => h.onMain _ (h.targets.1 _ hh)
  have hv : apart L W := fun _ hl hw => h.separation _ hw (h.targets.1 _ hl)
  have hw : inside W (diffV S L) := by
    intro i ht
    exact ⟨by rw [h.extra] at ht;exact ht.1,fun h' => hv _ h' ht⟩
  have h₁ := holesMono G (cutApart S L) (fun _ hh => hh) hw
  have h₂ := holesTotal G hv
  rw [h.cut.amount,contacts_comm] at h₂
  have h₃ := (h.lift.budget hi).2
  rw [h.cut.amount] at h₃
  have := h.toNoPairCase.cuts h.lift.full h.cut.amount
  omega

theorem unweighted (hp : 1≤p) :
    2*surcharge G R S W (unionV I B)+(d+5)≤(d+5)*(n-C.length) := by
  have hx := h.chosen hp
  have ho : apart W (unionV I B) := fun _ hw h' =>
    h.separation _ hw ((onUnion h.trace.cost.inI h.trace.cost.inJ) _ h')
  have hn : card (into G (unionV I B) x)=0 := by
    apply Nat.eq_zero_of_not_pos;intro hv
    obtain ⟨i,hi,he⟩ := cardPos hv
    have ha : A i := by
      rw [h.trace.anchor]
      exact ⟨(onUnion h.trace.cost.inI h.trace.cost.inJ) _ hi,he⟩
    exact hi.elim (h.trace.cost.leftGap _ ha) (h.trace.cost.rightGap _ ha)
  have ht := contactsMax (G:=G) (A:=without W x) (B:=unionV I B)
    (fun _ hh => ho _ hh.1)
    (fun _ hh => (h.trace.flagged h.peak (h.separation _ hh.1)).2.1)
  have := removeOneCard hx
  have := h.band.cost W (fun _ hh => hh) (by omega)
  have := h.lift.external
  have hw : n-C.length=card W+card (outside S) := by have := h.lengths;omega
  unfold surcharge;rw [contacts_step G ho hx,hn,hw]
  grind
end Scene

end
end MixedForest
