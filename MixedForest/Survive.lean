import MixedForest.BillScale

/-! # Keeping the full excess after disintegration -/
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


variable {s P₀ : Nat}

theorem richSet (hs : b+a=s) (ht : s+r≤card S) (hr : r≤card (lowIn G b S))
    (hh : splitValue (card S) s+chooseTwo (P₀-1) <
      countIn G S+a*r) :
    ∃ U, inside U S ∧ s+P₀≤card U ∧
      splitValue (card U) s+chooseTwo (P₀-1) < countIn G U ∧
      ∀ i, U i → s+1≤degreeIn G U i := by
  generalize he : card S=m
  induction m using Nat.strongRecOn generalizing S r with
  | ind m ih =>
    have hℓ : s<card S := by
      apply Nat.lt_of_not_ge;intro he'
      have hm := splitComplement (show 0+s=card S by omega)
      rw [show chooseTwo 0=0 from rfl,Nat.zero_add] at hm
      have hx' := countCap G S
      rw [show r=0 by omega,Nat.mul_zero] at hh
      omega
    have step (x : Fin n) (hx : S x)
        (hc : degreeIn G S x+a*r ≤ s+a*(r-1)) :
        ∃ U, inside U S ∧ s+P₀≤card U ∧
          splitValue (card U) s+chooseTwo (P₀-1) < countIn G U ∧
          ∀ i, U i → s+1≤degreeIn G U i := by
      have hrl : r-1≤ card (lowIn G b (without S x)) := by
        have h₀ : lowIn G b (without S x)=without (lowIn G b S) x := by
          funext j;apply propext;unfold lowIn without;grind
        rw [h₀]
        by_cases hy : lowIn G b S x
        · have := removeOneCard hy;omega
        rw [show without (lowIn G b S) x=lowIn G b S by
          funext i;apply propext;unfold without;grind]
        omega
      have h' := removeOneCard hx
      have hw := splitStep hℓ
      rw [←show card (without S x)=card S-1 by omega] at hw
      rw [eraseCount G S x] at hh
      obtain ⟨U,hU,hg⟩ := ih (card (without S x)) (by omega) (S:=without S x)
        (by omega) hrl (by omega) rfl
      exact ⟨U, fun i h => (hU _ h).1,hg⟩
    by_cases hl : 0<r
    · have hv : ∃ i, lowIn G b S i := by
        apply Classical.byContradiction;intro h
        have he : vertices (lowIn G b S)=[] :=
          List.eq_nil_iff_forall_not_mem.mpr (fun i h' => h ⟨_,vertexMem.mp h'⟩)
        have hz : card (lowIn G b S)=0 := congrArg List.length he
        omega
      obtain ⟨i,hi⟩ := hv
      have hD : degreeIn G S i≤deg G i := cardMono fun _ h => (indAdj.mp h).1
      apply step i hi.1
      have hu := Nat.mul_succ a (r-1)
      rw [show (r-1).succ=r by omega] at hu
      have := hi.2;omega
    have h₀ : r=0 := by omega
    rw [h₀,Nat.mul_zero,Nat.add_zero] at hh
    by_cases hu : ∃ x, S x ∧ degreeIn G S x≤s
    · obtain ⟨x,hx,hd⟩ := hu
      apply step x hx;rw [h₀,Nat.mul_zero];omega
    have hc := splitComplement (show card S-s+s=card S by omega)
    have := countCap G S
    refine ⟨S,fun _ h => h,?_,hh,fun i hi => Nat.lt_of_not_ge (fun h => hu ⟨_,hi,h⟩)⟩
    apply Nat.le_of_not_gt;intro hh'
    have := chooseMonotone (show card S-s≤P₀-1 by omega)
    omega


theorem FoldIncident.retain (h : FoldIncident c F G W A B a J)
    (hA : BestTile G W A [2*a+2]) (hB : BestTile G W B J)
    (hb : matchingBudget F=b+2) (hq : oddCount F=q) (ht : 2≤a)
    (hD : D+q=b+1) (hw : 5≤card W) (hl : 5≤q)
    (hh : 2*q≤b+1) (hp : b+1=2*q → soleExtra F=1) :
    ∃ U, inside U (unionV A B) ∧ b+q/2+retainP q≤card U ∧
      splitValue (card U) (b+q/2)+chooseTwo (retainP q-1)<countIn G U ∧
      ∀ i, U i → b+q/2+1≤degreeIn G U i := by
  let S := unionV A B
  have hn : F.sum=2*b+q+4 := by have := sum_eq_twice_budget_add_oddCount F;omega
  have hm := h.parameters.1
  have hS : card S=2*b+q+1+2 := by
    have := cardOutside S
    change card S+card (outside (unionV A B))=n at this
    rw [←h.rows] at this
    omega
  have h₂ : 2∈F := h.order.mem_iff.mpr (by simp)
  have hη : soleExtra F≤1 := by unfold soleExtra;split <;> omega
  obtain ⟨hh₁,hh₂⟩ := edgePalette h₂ h.least.space.1 hb rfl h.price
  rw [show F.sum-3=2*b+q+1 by omega] at hh₁
  have hM := retainComparison hl hh hp rfl rfl hD hη
    (show n=2*b+q+3+card W by omega) hh₁ hh₂
  have h₀ : saving (card W)≤2 ∧ 2*saving (card W)+5≤card W ∧ siteBonus q≤1 ∧
      saving (card W)+siteBonus q≤q/2 := by
    unfold saving siteBonus;repeat first | omega | split
  let r := min D (card (lowIn G b S))
  apply richSet (S:=S) (b:=b) (a:=q/2) (r:=r) rfl (by unfold r;omega) (by unfold r;omega)
  rw [hS]
  by_cases hz : D≤card (lowIn G b S)
  · have hu := h.bill hA hB hb hq ht hD (show 0≤2 by omega) (by omega)
      (show 0≤1 by omega) (show 0+0≤0 by omega)
    rw [show r=D from Nat.min_eq_left hz]
    have hZ := Nat.mul_le_mul_right D h₀.2.2.2
    rw [Nat.add_mul] at hZ
    have ht := Nat.mul_le_mul_left (siteBonus q) (show 1≤D by omega)
    unfold S;omega
  rw [show r=card (lowIn G b S) from Nat.min_eq_right (by omega)]
  have hu := h.bill hA hB hb hq ht hD h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2
  unfold S;omega

end
end MixedForest
