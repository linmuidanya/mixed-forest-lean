import MixedForest.OnePuncture

/-! # A cut with an extra label and only two exceptional rows -/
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
variable {h0 π g0 ν α β γ k₀ : Nat}

/-- The price of a cut of size b + 1 in the forcing palette. -/
theorem NoPairCase.higherCut (h : NoPairCase c F q b η)
    (hr : rep c G) (hc : card A=b+1) :
    missing G A + holes G A (outside A)+advance n q b η+2+η≤
      countIn G (outside A)+card (outside A) := by
  have hh := contactsAll G A
  rw [contacts_comm] at hh
  have hf := holesTotal G (A:=A) (B:=outside A) (fun _ h h' => h' h)
  have he := missingEq G A
  have hc' := cardOutside A
  have hl := congrArg (b*·) hc'
  have hs := splitExact (show b≤n by omega)
  have ht := twiceChoose b
  have hk := twiceChoose (b+1)
  have hp := h.palette
  have hsz := repSize hr
  have hD : splitValue n b+advance n q b η+2+η≤size G := by
    unfold advance;omega
  rw [hc] at hf he hl
  have : chooseTwo (b+1) + (b+1)*card (outside A)=splitValue n b +card (outside A) := by grind
  omega

theorem lowerHoleGate (ha : apart A V) (hi : inside U A)
    (hr : ∀i,U i → card (into G V i)<card V)
    (he : holes G A V≤card U+δ) (ht : inside T A)
    (hk : ∀ i,T i → card (into G V i)+(k+1)≤card V) :
    k*card T≤δ := by
  have hu := holesFloor G (show apart T V from fun _ h => ha _ (ht _ h))
    (show inside T T from fun _ h => h) hk
  rw [Nat.add_mul,Nat.one_mul] at hu
  have hy : inside (diffV U T) (diffV A T) := fun _ h => ⟨hi _ h.1,h.2⟩
  have hv := holesFloor (k:=1) G (show apart (diffV A T) V from
    fun _ h => ha _ h.1) hy (fun _ h => hr _ h.1)
  have := holesSplit G ha ht
  have := cardAfter U T
  omega

theorem perRowPrice (ha : apart A V) (hi : inside U A)
    (hr : ∀i,U i → card (into G V i)<card V)
    (he : holes G A V≤card U+δ) (hx : A x) :
    card V≤card (into G V x)+1+δ := by
  have hu := holesStep G ha hx
  have hy : inside (without U x) (without A x) := fun _ h => ⟨hi _ h.1,h.2⟩
  have hv := holesFloor (k:=1) G (show apart (without A x) V from
    fun _ h => ha _ h.1) hy (fun _ h => hr _ h.1)
  have := cardMinAfter U x
  omega

/-- At most one row may miss two or more labels, even if the two
    exceptional rows have no deficit. -/
structure ThinBoard (G : Graph n) (T U : VSet n) (q : Nat) : Prop where
  large : 5≤card T
  rows : card T+q+4≤card (outside T)
  included : inside U (outside T)
  typical : ∀i,U i → card (into G T i)<card T
  price : holes G (outside T) T ≤ card U+1
  total : holes G T (outside T) + 1 ≤ card (outside T)
  degree : ∀i,T i → 3≤card (into G (outside T) i)

namespace ThinBoard
variable (h : ThinBoard G T U q)
include h

theorem most (hx : outside T x) : 3≤card (into G T x) := by
  have := perRowPrice (fun _ hv ht => hv ht) h.included h.typical h.price hx
  have := h.large;omega

theorem thin (hr : rainbow c G) (a : Nat) (hx : inside V (outside T))
    (hbad : ∀i,V i → card (into (EvenForest.discard c G [a]) T i)+(k+1)≤card T) :
    k*card V≤2 := by
  have ha := afterSingleColor hr (a:=a) (R:=EvenForest.discard c G [a]) (fun _ h => h)
    (outside T) T
  refine lowerHoleGate (δ:=2) (k:=k) (fun _ h ht => h ht) h.included ?_
    (by have := h.price;omega) hx hbad
  intro i hi
  exact Nat.lt_of_le_of_lt (fewerInto T i (colorTrim hr a).1) (h.typical i hi)
end ThinBoard


namespace ThinBoard
variable (h : ThinBoard G T U q)
include h

theorem lightRoom (hr : rainbow c G) (a : Nat) (hx : inside V (outside T))
    (hs : card T+q+2≤card V) :
    Roomy (EvenForest.discard c G [a]) T V (card T+q) (2*q) := by
  intro j hj hh Z hz
  apply Classical.byContradiction;intro hn
  have h₁ := cardAfter V Z
  have h₂ := h.thin hr a (V:=diffV V Z) (k:=1) (fun _ h => hx _ h.1) (by
    intro i hi
    have ht : ¬card T<card (into (EvenForest.discard c G [a]) T i)+rowNeed (card T+q) (2*q) j :=
      fun h => hn ⟨i,hi.1,hi.2,h⟩
    unfold rowNeed at ht;omega)
  omega

theorem lightPartner (hr : rainbow c G) (a : Nat) (hx : inside V (outside T))
    (hd : ∀i,T i → 2≤card (into (EvenForest.discard c G [a]) V i)) :
    TwoPartners (EvenForest.discard c G [a]) T V := by
  intro i hi j _
  let H := EvenForest.discard c G [a]
  by_cases hh : ∃y,into H V i y ∧ 3≤card (into H T y)
  · obtain ⟨y,hy,he⟩ := hh;exact mateBySize hy.1 hy.2 he j
  have hu := h.thin hr a (V:=into H V i) (k:=2) (fun _ h => hx _ h.1) (by
    intro y hy
    have hv : ¬3≤card (into H T y) := fun h => hh ⟨y,hy,h⟩
    have := h.large;unfold H at hv;omega)
  have ht := hd _ hi;unfold H at hu;omega
end ThinBoard


namespace ThinBoard
variable (h : ThinBoard G T U q)
include h

theorem twoFree : ∃ y z, y≠z ∧ outside T y ∧ outside T z ∧
    ∀i,T i → 3≤card (into G (freeAfter T (verts [y,z])) i) := by
  have hm : 9≤card (outside T) := by have := h.large;have := h.rows;omega
  have ht : apart T (outside T) := fun _ hi hy => hy hi
  obtain ⟨y,z,hy,hz,hn,hc⟩ : ∃ y z, outside T y ∧ outside T z ∧ y≠z ∧
      (∀ i,T i → card (into G (outside T) i)≤4 → ¬adj G i y ∧ ¬adj G i z) := by
    by_cases hs : ∃i,T i ∧ card (into G (outside T) i)≤4
    · obtain ⟨i,hi,hf⟩ := hs
      obtain ⟨y,z,hy,hz,hn⟩ := twoVerts (A:=diffV (outside T) (into G (outside T) i)) (by
        have := cardAfter (outside T) (into G (outside T) i);omega)
      refine ⟨y,z,hy.1,hz.1,hn,?_⟩
      intro j hj h'
      by_cases he : j=i
      · subst j;exact ⟨fun h => hy.2 ⟨hy.1,h⟩,fun h => hz.2 ⟨hz.1,h⟩⟩
      have := holesStep G ht hi
      have := holesStep G (show apart (without T i) (outside T) from
        fun _ h => ht _ h.1) (show without T i j from ⟨hj,he⟩)
      have := h.total;omega
    obtain ⟨y,z,hy,hz,hn⟩ := twoVerts (A:=outside T) (by omega)
    exact ⟨y,z,hy,hz,hn,fun i hi hf => (hs ⟨i,hi,hf⟩).elim⟩
  refine ⟨y,z,hn,hy,hz,?_⟩
  intro i hi
  let K := verts [y,z]
  have hK : card K=2 := cardList (show [y,z].Nodup by simpa using hn)
  have he : diffV (into G (outside T) i) K = into G (freeAfter T K) i := by
    funext j;apply propext;simp [diffV,into,freeAfter,and_assoc,and_comm]
  by_cases ha : card (into G (outside T) i)≤4
  · apply Nat.le_trans (h.degree i hi)
    apply cardMono
    rintro v ⟨hv,he'⟩
    refine ⟨⟨hv,?_⟩,he'⟩
    simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl)
    · exact (hc i hi ha).1 he'
    exact (hc i hi ha).2 he'
  have hh := cardAfter (into G (outside T) i) K
  rw [he] at hh
  change 3≤card (into G (freeAfter T K) i)
  omega

theorem finish (hc : NoPairCase c F q b η) (hq : 2≤q)
    (hr : rep c G) (hb : card T=b+1) : False := by
  obtain ⟨y,z,hn,hy,hz,hf⟩ := h.twoFree
  let K := verts [y,z]
  let V := freeAfter T K
  let a := col c y z
  let H := EvenForest.discard c G [a]
  have hn' : apart K T := by
    intro i hi;simp [K,verts] at hi;rcases hi with rfl|rfl <;> assumption
  have hiV : inside V (outside T) := fun _ h => h.1
  have ht := colorTrim hr.1 a
  have hd : ∀ i,T i → 2≤card (into H V i) := by
    intro i hi
    have := trimDegree ht V i;have hu := hf _ hi
    change 3≤card (into G V i) at hu
    unfold H;omega
  have hs : card T+q+2≤card V := by
    have := cardOutside T;have := h.rows
    have hh := freeAfterSize hn'
    rw [show card K=2 from cardList (show [y,z].Nodup by simpa using hn)] at hh
    unfold V;omega
  obtain ⟨i,hi,he⟩ := cardPos (show 0<card (into H T z) by
    have := trimDegree ht T z;have := h.most hz;unfold H;omega)
  obtain ⟨R,hr',ha,hb'⟩ := prescribe hr (L:=[(y,z)]) (by simpa using hn) (by simp)
  exact hc.shortStart hq hr' hb' rfl (ha (y,z) (by simp)) hi (carryAdj hb' he)
    hb hn' hd (h.lightPartner hr.1 a hiV hd) (h.lightRoom hr.1 a hiV hs)
end ThinBoard


theorem NoPairCase.smallOutside (h : NoPairCase c F q b η)
    (hq : 2≤q) (he : evenCount F≤2) (hr : rep c G)
    (hb : card T=b+1) (hg : 2*b+q+7≤n)
    (hs : countIn G (outside T)≤1)
    (hi : T i) (hc : card (into G (outside T) i)≤2) : False := by
  have hm := h.params
  have ht : outside (without T i) i := fun h => h.2 rfl
  have hx : without (outside (without T i)) i=outside T := by
    funext j;apply propext;simp only [without,outside];grind
  have hv : into G (outside (without T i)) i=into G (outside T) i := by
    funext j;apply propext;simp only [without,outside,into]
    have : adj G i j → j≠i := fun h => Ne.symm (adjNe h)
    grind
  have hh := eraseCount G (outside (without T i)) i
  rw [hx,←intoEq G ht,hv] at hh
  have h₁ := removeOneCard hi
  refine h.protected hq he hr (A:=without T i) (by omega) (D:=1) ?_ (by omega)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k hk
    have := Nat.mul_le_mul_right k (show 2≤b-2 by omega)
    have hk' : k=0 := by omega
    subst k;unfold residualNeed;rw [show chooseTwo 0=0 by decide];omega
  intro k hk;unfold guardLoss at hk;omega

end
end MixedForest
