import MixedForest.OnBlock

/-! # Circumference and the two Kopylov endpoint prices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}


theorem connectedSize (hc : connected G S) : 0<card S := by
  obtain ⟨x,hx⟩ := hc.1
  have := removeOneCard hx
  omega

theorem globalCycleBound (hi : internalRep c 𝒯 G)
    (hf : crossCount c 𝒯+1≤𝒯.length) (hc : longestCycle G (allV n) C) :
    2*UsesColors c+C.length ≤ C.length*n := by
  have hl := hc.1.1
  have ho (S) (hs : S∈𝒯) : 2*countIn G S + C.length≤C.length*card S := by
    apply egCycleBound (by omega) (connectedSize (hi.2.2.1 S hs))
    exact fun Q hq => hc.2 _ (cycleWiden hq (fun _ _ => trivial))
  obtain ⟨S,hs,_⟩ := partContains hi (cycleVertexTwoConnected hc.1).2.1
  have hy := partsLeft hi hs hf (d:=C.length) (by
    intro B hb _
    have := ho B hb
    omega)
  have := ho S hs
  have hh := congrArg (C.length*·) (Nat.add_sub_of_le (cardLe S))
  rw [Nat.mul_add] at hh
  omega

theorem globalBranchCost (hi : internalRep c 𝒯 G) (hf : crossCount c 𝒯+1≤𝒯.length)
    (hB : cycleBlock G C B) (h : NoString c N) (hN : 0<N)
    (hk : 2≤k) (hg : N≤C.length+k) :
    2*UsesColors c≤2*countIn G B+k*(n-card B) := by
  obtain ⟨S,hs,hsb⟩ := partContains hi hB.2.1.2.1.2.1
  have hp : pathOn G S C := (dcOpen (show cycleOn G S C from
    ⟨hB.1.1.1,hB.1.1.2.1,fun x hx => hsb x (hB.2.2 x hx),hB.1.1.2.2.2⟩)).1
  have hm := h.offPart hN hi hs hf hp hk (by omega)
  have hh := blockCharge hB (hi.2.2.1 S hs) hsb (by
    rintro ⟨P,hp',hl⟩
    have := h.short hN hi.2.1 hp'
    omega) hN hk hg
  have h₁ := cardLe S
  have h₂ := cardMono hsb
  rw [show n-card B=(n-card S)+(card S-card B) by omega,Nat.mul_add]
  omega

theorem kopylovSides (hv : a+1≤m) (ha : 4≤a) :
    EvenForest.h m (a+1) 2 < chooseTwo a+2*(m-a) ∧
    EvenForest.h m (a+1) ((a+1-1)/2) = splitValue m (a/2) + a%2 := by
  unfold EvenForest.h
  rw [Nat.add_sub_cancel]
  constructor
  · have ht := nextChoose (a-1)
    rw [show a-1+1=a by omega] at ht
    rw [show a+1-2=a-1 by omega]
    omega
  have hs := splitExact (n:=m) (b:=a/2) (by omega)
  have hx : m+a/2=(m+a/2-(a+1))+(a+1) := by omega
  have hh := congrArg (a/2*·) hx
  have he := nextChoose (a/2+1)
  have hc := twiceChoose (a/2+1)
  have ht : a%2=0 ∨ a%2=1 := by omega
  rcases ht with h|h
  · rw [show a+1-a/2=a/2+1 by omega]
    generalize h₁ : a/2=t at *
    have := congrArg (t*·) (show a=2*t by omega)
    grind
  rw [show a+1-a/2=a/2+1+1 by omega]
  generalize h₁ : a/2=t at *
  have := congrArg (t*·) (show a=2*t+1 by omega)
  grind

theorem kopylovBlock (hB : cycleBlock G C B) :
    (countIn G B≤chooseTwo C.length+2*(card B-C.length) ∧
      (4≤C.length → C.length<card B →
       countIn G B<chooseTwo C.length+2*(card B-C.length))) ∨
      countIn G B≤splitValue (card B) (C.length/2) + C.length%2 := by
  have hle : C.length≤card B := by rw [←cardList hB.1.1.2.1];exact cardMono hB.2.2
  have hc := hB.2.1.2.1
  have hh : ∀ Q, cycleOn G B Q → Q.length≤C.length :=
    fun _ hq => hB.1.2 _ (cycleWiden hq (fun _ _ => trivial))
  have hl := hB.1.1.1
  by_cases he : C.length = card B
  · left
    have := partCliqueBound G B
    rw [he];omega
  by_cases ha : C.length=3
  · have := egCycleBound (by omega : 2≤C.length) (by omega : 0<card B) hh
    rw [ha] at this ⊢
    have : chooseTwo 3=3 := rfl
    left;omega
  have hd := kopylovCycle hc (k:=C.length+1) (by omega) (by omega)
    (fun Q hq => Nat.lt_succ_of_le (hh Q hq))
  obtain ⟨hy,hz⟩ := kopylovSides (show C.length+1≤card B by omega) (by omega)
  omega


theorem linearConvert (h₁ : d≤b) (h₂ : b≤n) (h₃ : d≤m) (h₄ : m≤n) :
    splitValue m d+d*(n-m) ≤ splitValue n b := by
  have hu := splitExact h₃
  have hv := splitExact (n:=n) (b:=d) (by omega)
  have hh := congrArg (d*·) (Nat.add_sub_of_le h₄)
  rw [Nat.mul_add] at hh
  have := splitMono h₁ h₂
  omega

theorem blockEndpoint (hB : cycleBlock G C B)
    (hK : 2*k≤2*countIn G B+D*(n-card B))
    (hD : 4≤D) (hb : b≤n) (hc : C.length≤2*b+1)
    (hc' : b≤C.length) (hm : D≤2*b) (hf : splitValue n b+2≤k) :
    2*k≤2*chooseTwo C.length + D*(n-C.length) ∧
      (4≤C.length → 2*k=2*chooseTwo C.length + D*(n-C.length) →
        card B=C.length ∧ countIn G B=chooseTwo C.length) := by
  have hle : C.length≤card B := by rw [←cardList hB.1.1.2.1];exact cardMono hB.2.2
  have hu := cardLe B
  have hh := congrArg (D*·) (show n-C.length=(card B-C.length)+(n-card B) by omega)
  rw [Nat.mul_add] at hh
  rcases kopylovBlock hB with ⟨ha,hc⟩|ha
  · have := Nat.mul_le_mul_right (card B-C.length) hD
    refine ⟨by omega,fun hd he => ?_⟩
    have h₁ : card B=C.length := by have := hc hd; omega
    rw [h₁] at ha hK
    exact ⟨h₁,by omega⟩
  have hl := linearConvert (b:=b) (d:=b) (by omega) hb (by omega : b≤card B) hu
  have := splitMono (show C.length/2≤b by omega) (by omega : b≤card B)
  have hh := Nat.mul_le_mul_right (n-card B) hm
  rw [Nat.mul_assoc] at hh
  omega

end
end MixedForest
