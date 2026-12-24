import MixedForest.EdgeTop

/-! # A Kopylov block inside the vertices left by a real edge -/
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


theorem partContaining (hc : cycleOn G S C) :
    ∃ A, component G S A ∧ inside (verts C) A := by
  have hh := pathVertexConnected (openCycle (allCycle hc)).1
  obtain ⟨i,hi⟩ := hh.1
  obtain ⟨A,ha,h₀⟩ := componentAt G (hc.2.2.1 i hi)
  exact ⟨A,ha,contain ha hh hc.2.2.1 hi h₀⟩

theorem insideCycleBlock (hc : longestCycle G S C)
    (ha : inside A S) (h₀ : connected G A) (h₁ : inside (verts C) A)
    (hN : 0<N) (hn : ¬hasPath G S N) (hk : 2≤D) (hd : N≤C.length+D) :
    ∃ B, cycleBlock (induced G A) C B ∧ inside B A ∧
      2*countIn G A ≤ 2*countIn (induced G A) B + D*(card A-card B) := by
  have he : longestCycle (induced G A) (allV n) C := by
    refine ⟨⟨hc.1.1,hc.1.2.1,fun _ _ => trivial,?_⟩,?_⟩
    · intro e he
      have hh := cycleV he
      exact ⟨hc.1.2.2.2 e he,h₁ _ hh.1,h₁ _ hh.2⟩
    intro Q hq
    have hi := (supportPath (openCycle hq).1 (by have := hq.1;omega)).2.2.1
    exact hc.2 _ ⟨hq.1,hq.2.1,fun _ h => ha _ (hi _ h), fun _ h => (hq.2.2.2 _ h).1⟩
  obtain ⟨B,hB⟩ := cycleBlockExists he
  have hM := inducedComponent h₀
  obtain ⟨i,hi⟩ := (pathVertexConnected (openCycle he.1).1).1
  have hB' := contain hM hB.2.1.2.1.2.1 (fun _ _ => trivial) (hB.2.2 i hi) (h₁ i hi)
  have hx : ¬hasPath (induced G A) A N := by
    rintro ⟨Q,hq,hl⟩
    exact hn ⟨_,pathWiden (forgetPath hq) ha,hl⟩
  have hb := blockCharge hB hM.2.1 hB' hx hN hk hd
  have hz : countIn (induced G A) A=countIn G A := by
    unfold countIn;congr 1;funext e;apply propext;unfold induced;grind
  rw [hz] at hb
  exact ⟨B,hB,hB',hb⟩

theorem splitGrows (h : a<b) (hm : b<m) : splitValue m a < splitValue m b := by
  have hx := splitMono (show a+1≤b by omega) (Nat.le_of_lt hm)
  have hy := splitExact (show a+1≤m by omega)
  have hz := splitExact (show a≤m by omega)
  rw [nextChoose,Nat.succ_mul] at hy
  omega

theorem residualEndpoint (hB : cycleBlock G C B) (hu : card B≤m)
    (hk : 2*k≤2*countIn G B+D*(m-card B))
    (hc : C.length≤2*b) (hl : b<C.length)
    (hD : 4≤D) (hd : D≤2*b) (he : splitValue m b<k) :
    2*k≤2*chooseTwo C.length+D*(m-C.length) := by
  have hb : C.length≤card B := by
    rw [←cardList hB.1.1.2.1];exact cardMono hB.2.2
  rcases kopylovBlock hB with hh|hh
  · have ht := Nat.mul_le_mul_right (card B-C.length) hD
    have hx := congrArg (D*·) (show m-C.length=card B-C.length+(m-card B) by omega)
    rw [Nat.mul_add] at hx
    omega
  have hy : countIn G B≤splitValue (card B) b := by
    by_cases h : C.length=2*b
    · rwa [show C.length/2=b by omega,show C.length%2=0 by omega,Nat.add_zero] at hh
    have := splitGrows (show C.length/2<b by omega) (show b<card B by omega)
    omega
  have h₁ := linearConvert (Nat.le_refl b) (by omega : b≤m) (by omega : b≤card B) hu
  have h₂ := Nat.mul_le_mul_right (m-card B) hd
  rw [Nat.mul_assoc] at h₂
  omega

namespace EdgeResidual
variable (h : EdgeResidual c F q b η w R u v)
include h

theorem block (hc : longestCycle R (free u v) C) (hl : C.length≤2*b)
    (hh : b<C.length) (hD : D=2*b+q+3-C.length) (hd : D≤2*b) :
    2*countIn R (free u v) ≤ 2*chooseTwo C.length+D*(card (free u v)-C.length) := by
  have hs := h.params
  obtain ⟨A,hA,hi⟩ := partContaining hc.1
  obtain ⟨B,hB,hBA,hk⟩ := insideCycleBlock hc hA.1 hA.2.1 hi (by omega)
    h.avoidsPath (D:=D) (by omega) (by omega)
  obtain ⟨hE,hM⟩ := componentSplit hA
  have h₀ : 2*countIn R (diffV (free u v) A) ≤ D*card (diffV (free u v) A) := by
    by_cases hx : 0<card (diffV (free u v) A)
    · have hx' := componentExterior h.res (by omega) h.avoid hc.1 hA hi (by omega) hx
      rw [show F.sum-1-C.length=D by omega] at hx';omega
    rw [emptyCount R (by omega)];omega
  have h₁ := cardMono hBA
  have h₂ := cardMono hA.1
  apply residualEndpoint hB (by omega) _ hl hh (by omega) hd
  · have := h.floor;unfold reserveMargin at this;split at this <;> omega
  rw [show card (free u v)-card B=(card A-card B)+card (diffV (free u v) A) by omega,
    Nat.mul_add]
  omega
end EdgeResidual


theorem floorCircumference (hb : 2≤b) (hM : 2*b+5≤m)
    (hf : splitValue m b+1≤E) (hf' : b=2 → splitValue m b+2≤E) (he : 2*E+ℓ≤ℓ*m) :
    3*b+2<2*ℓ := by
  have hs := splitExact (show b≤m by omega)
  have hc := twiceChoose (b+1)
  apply Nat.lt_of_not_ge; intro hn
  have h₀ := Nat.mul_le_mul_right (m-1) hn
  have h₁ := congrArg (ℓ*·) (show m-1+1=m by omega)
  have h₂ := congrArg (b*·) (show m-1+1=m by omega)
  have h₃ := Nat.mul_le_mul_right (m-(2*b+5)) hb
  have h₄ := congrArg (b*·) (show m-(2*b+5)+(2*b+5)=m by omega)
  have := Nat.sub_add_cancel (show 1≤m by omega)
  have := Nat.sub_add_cancel hM
  by_cases hh : b=2
  · have := hf' hh;subst b;grind
  grind

theorem shortBlockNumber (hq : 2≤q) (hb : 3≤b)
    (hk : ℓ+d=2*b+q+1) (hl : 3*b+2<2*ℓ) (hu : ℓ≤2*b)
    (hw : (q=2 ∧ w+firstTax q w≤b) ∨ (3≤q ∧ w+firstTax q w≤b+1)) :
    2*chooseTwo ℓ + (d+2)*(w+d)+4*b+2*firstTax q w <
      2*chooseTwo (2*b+q+1)+2 := by
  have h₀ := twiceChoose ℓ
  have h₁ := twiceChoose (2*b+q+1)
  rw [←hk] at h₁
  rw [←hk]
  have h₂ := Nat.mul_le_mul_left d (show 3*b+3≤2*ℓ by omega)
  have h₃ := congrArg (d*·) hk
  rcases hw with ⟨he,hw⟩|⟨he,hw⟩
  · have := Nat.mul_le_mul_left d hw
    have := Nat.mul_le_mul_left b (show 3≤d by omega)
    grind
  have := Nat.mul_le_mul_left d hw
  have := Nat.mul_le_mul_left b (show 4≤d by omega)
  have h₄ := Nat.mul_le_mul_left d (show 1≤b by omega)
  have h₅ := Nat.mul_le_mul_right (d-4) hb
  have := Nat.sub_add_cancel (show 4≤d by omega)
  have := congrArg (b*·) (show d-4+4=d by omega)
  grind

namespace EdgeResidual
variable (h : EdgeResidual c F q b η w R u v)
include h

theorem boundedWidth (hb : 3≤b) :
    (q=2 ∧ w+firstTax q w≤b) ∨ (3≤q ∧ w+firstTax q w≤b+1) := by
  have hp := h.params
  have hh := h.ceiling
  unfold firstTax
  by_cases hq : q=2
  · left;refine ⟨hq,?_⟩
    split
    · omega
    apply Nat.le_of_not_gt;intro h'
    have h₁ := Nat.mul_le_mul_left (2*b) (show b+1≤w by omega)
    have h₂ := Nat.mul_le_mul_left b hb
    subst q;grind
  have hr := h.stronger (by omega)
  right;refine ⟨by omega,?_⟩
  split
  · omega
  apply Nat.le_of_not_gt;intro h'
  have h₁ := Nat.mul_le_mul_left (2*b) (show b+2≤w by omega)
  have h₂ := Nat.mul_le_mul_left b hr
  have h₃ := Nat.mul_le_mul (show q≤4 by omega) (show q+1≤5 by omega)
  grind

theorem window : ∃ C, longestCycle R (free u v) C ∧ 2*b+1≤C.length ∧ C.length≤2*b+q := by
  have hp := h.params
  let M := card (free u v)
  have hm : 2*b+5≤M := by unfold M;omega
  have hf : splitValue M b+1≤countIn R (free u v) := by
    have := h.floor;unfold reserveMargin at this;unfold M;split at this <;> omega
  have hs := splitExact (show 2≤M by omega)
  rw [show chooseTwo 3=3 by decide] at hs
  have := splitMono (show 2≤b by omega) (show b≤M by omega)
  obtain ⟨C,hc,hl⟩ := cycleMax (S:=free u v) (G:=R) (by decide : 2≤2)
    (by change 0<M;omega) (by change 2*M<_ ;omega)
  have hu : C.length≤2*b+q := by
    have ht : C.length≠2*b+q+1 := h.topImpossible hc.1
    apply Nat.le_of_not_gt;intro h'
    exact h.avoidsPath (pathLengthDown (dcOpen hc.1).1 (by omega) (by omega))
  refine ⟨C,hc,?_,hu⟩
  have he := egCycleBound (show 2≤C.length by omega) (show 0<card (free u v) by
    change 0<M;omega) hc.2
  have hg := floorCircumference (by omega) hm hf (by
    intro hb;have := (h.special hb).1;have := h.floor
    unfold M;unfold reserveMargin at this;split at this <;> omega) he
  by_cases hb : b=2
  · omega
  apply Nat.le_of_not_gt;intro ht
  let d := 2*b+q+1-C.length
  have hd : C.length+d=2*b+q+1 := by unfold d;omega
  have hh' : q≤b ∧ 2*q≤b+1 := by have := h.stronger;omega
  have hm' : card (free u v)-C.length=w+d := by omega
  have hh := h.block hc (by omega) (by omega) (D:=d+2) (by omega) (by omega)
  rw [hm'] at hh
  have := shortBlockNumber (by omega) (by omega) hd hg (by omega) (h.boundedWidth (by omega))
  have := h.second
  omega
end EdgeResidual

end
end MixedForest
