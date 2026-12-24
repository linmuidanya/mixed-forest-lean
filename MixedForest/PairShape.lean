import MixedForest.FoldSource

/-! # Ordering two odd paths and paying for the reserve -/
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


def twinOrders (a t d : Nat) : List Nat :=
  2::(2*a+1)::(2*t+1)::evenSpare d

theorem twoOddShape (h : IsMixed F) (h₂ : 2∈F) (hq : oddCount F=2)
    (he : evenCount F≤2) :
    ∃ a t d, 1≤t ∧ t≤a ∧ F.Perm (twinOrders a t d) := by
  have hh := List.perm_cons_erase h₂
  obtain ⟨E,O,hp,hE,hO,hs,hl,-⟩ := splitParity (F.erase 2)
  have hF := hh.trans ((hp.trans List.perm_append_comm).cons 2)
  have ht := (perm_parameters hh).2.1
  rw [oddCount] at ht
  have hL : O.length=2 := by omega
  obtain ⟨i,j,rfl⟩ : ∃ i j, O=[i,j] := by
    rcases O with _ | ⟨i,_|⟨j,_|⟨x,l⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at hL <;> try omega
    exact ⟨_,_,rfl⟩
  have hi := h.1 i (hF.mem_iff.mpr (by simp))
  have hj := h.1 j (hF.mem_iff.mpr (by simp))
  have hi' := hO i (by simp)
  have hj' := hO j (by simp)
  have hi₂ : i=2*(i/2)+1 := by omega
  have hj₂ : j=2*(j/2)+1 := by omega
  have hsize := hF.length_eq
  simp only [List.length_cons,List.length_append,List.length_nil] at hsize
  have hl' : E.length≤1 := by have := count_components F;omega
  have heq : E=evenSpare (matchingBudget E) := by
    cases E with
    | nil => rfl
    | cons e E =>
      have hh := h.1 e (hF.mem_iff.mpr (by simp))
      have := hE e (by simp)
      have hz : E=[] := by simp at hl';exact hl'
      subst E
      simp [evenSpare,matchingBudget,show e/2≠0 by omega,show 2*(e/2)=e by omega]
  simp only [List.cons_append,List.nil_append] at hF
  by_cases hle : j≤i
  · refine ⟨i/2,j/2,matchingBudget E,by omega,by omega,?_⟩
    unfold twinOrders;rw [←heq,←hi₂,←hj₂];exact hF
  refine ⟨j/2,i/2,matchingBudget E,by omega,by omega,?_⟩
  unfold twinOrders;rw [←heq,←hi₂,←hj₂]
  exact hF.trans ((List.Perm.swap ..).cons _)

theorem evenSpareParams (d : Nat) : (evenSpare d).sum=2*d ∧
    matchingBudget (evenSpare d)=d ∧ oddCount (evenSpare d)=0 ∧
    (evenSpare d).length≤1 ∧ ((evenSpare d).length=0 ↔ d=0) := by
  unfold evenSpare;split <;> simp [matchingBudget,oddCount] <;> omega

theorem twinParams (hp : F.Perm (twinOrders a t d)) :
    F.sum=2*(a+t+d)+4 ∧ matchingBudget F=a+t+d+1 ∧ oddCount F=2 ∧
    (soleExtra F=1 ↔ d=0) := by
  have := evenSpareParams d
  obtain ⟨hm,ho,he⟩ := perm_parameters hp
  have hs := perm_total hp
  have hl := hp.length_eq
  have hc := count_components F
  simp only [twinOrders,matchingBudget,oddCount,List.sum_cons,List.length_cons] at hm ho hs hl
  unfold soleExtra;split <;> omega

theorem twoOddPrice (h : IsMixed F) (h₂ : 2∈F) (hq : oddCount F=2)
    (he : evenCount F≤2) (hn : F.sum<n) (hi : 5*F.sum<4*n+14)
    (hc : mixedValue n F<UsesColors c) (hno : ¬HasRainbowCopy c F)
    (hr : Reserved c R u v (allV n)) :
    UsesColors c≤countIn R (free u v)+2*(matchingBudget F-2)+1+
      (if n=F.sum+1 then 1 else 0) ∧
    UsesColors c≤antiRamsey (n-1) F+(matchingBudget F-2) := by
  obtain ⟨a,t,d,ht,ha,hp⟩ := twoOddShape h h₂ hq he
  obtain ⟨hs,hm,-⟩ := twinParams hp
  unfold twinOrders at hp
  obtain ⟨hj,ho⟩ := oneFoldList h (by omega) hp
  have hJ := oneOddClassification hj (by omega) (n:=n)
    (by have := (evenSpareParams d).1;simp only [List.sum_cons];omega)
  obtain ⟨G,W,A,B,hG⟩ := getSingleFold (foldedCopy hp hn hJ hc)
    (fun ht => hno (rainbowContain (perm_contained hp) ht)) (by omega)
  have hh := hG.sizes.1
  rw [List.sum_cons,(evenSpareParams d).1] at hh
  obtain ⟨h₀,z,hl⟩ := hG.smallPrice hr rfl ht (by omega) (by omega) (by omega)
  have hu := solePrice hG.full hno z
  have hd : card (soleNeighbors c G z)≤deg G z :=
    cardMono (show inside (soleNeighbors c G z) (neighbors G z) from fun _ h => h.1)
  constructor
  · split at h₀ <;> split <;> omega
  omega

end
end MixedForest
