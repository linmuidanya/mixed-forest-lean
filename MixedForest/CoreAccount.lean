import MixedForest.LastDebit

/-! # Deriving the numerical account from the selected representative -/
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


theorem adjacentToSome (hc : connected G L) (hx : L x)
    (hy : L y) (he : x≠y) : 0<degreeIn G L x := by
  have hn : ∃ z,L z ∧ adj G x z := by
    apply Classical.byContradiction;intro hp
    have h := propagate hc hx (T:=fun i => i=x) rfl (by
      rintro i j rfl _ hj ha
      exact False.elim (hp ⟨_,hj,ha⟩))
    exact he (h y hy).symm
  obtain ⟨z,hz,ha⟩ := hn
  have h := removeOneCard (X:=neighbors (induced G L) x) (x:=z) (indAdj.mpr ⟨ha,hx,hz⟩)
  unfold degreeIn deg;omega

theorem allCharged (hc : ∀ i, X i → D≤2*degreeIn R X i+3) :
    D*card X≤4*countIn R X+3*card X := by
  by_cases h : 0<card X
  · obtain ⟨x,hx⟩ := cardPos h
    obtain ⟨d,⟨y,hy,hk⟩,hm⟩ := natMinimum
      (fun d => ∃ x, X x ∧ degreeIn R X x=d) ⟨_,_,hx,rfl⟩
    have he := costDegree (G:=R) (S:=X) (k:=d) (fun i hi => hm _ ⟨i,hi,rfl⟩)
    have h₁ := Nat.mul_le_mul_right (card X) (hc y hy)
    rw [Nat.add_mul,Nat.mul_assoc,hk] at h₁
    omega
  rw [show card X=0 by omega,Nat.mul_zero];omega

variable {s : Nat}
namespace CoreJoin
variable (h : CoreJoin c F q b η k s w G U W R L u v)
include h

theorem charge {j₀ : Nat} (a : MainPeel R U L B k j₀) :
    ∃ ξ m D μ, CoreDebit q b η k w ξ (card B) (card U) j₀
        (card (diffV (free u v) L)) m D μ (countIn R (diffV (free u v) L)) ∧
      μ+countIn R B=chooseTwo (card B) := by
  have hv := h.kept
  obtain ⟨ξ,hξ⟩ := Nat.exists_eq_add_of_le hv.first
  have hw := hv.width
  have hb := hv.budget
  have hq := hv.many
  have hk := hv.index
  have hS := hv.level
  have hw' := hv.wide
  have ha := edgeWidth_cost hq hv.flag (show n=2*b+q+3+w by omega) hk
  have hr := hv.second
  have he := hv.early
  have hd := splitStep (by omega : b<n)
  have h₁ : 2*b*(w-1)<edgeWidth q b η := by
    have hx : 2*b≤2*b*w := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have h₂ : 2*b*w≤edgeWidth q b η+2*ξ := by omega
  have hf := h.saved
  have hg := hf.part
  have hu := hv.lower
  have ht := hf.contains
  have hL := componentSplit hg
  have hT := free_card (adjNe hf.pair)
  have hI := a.sum
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (cardMono a.outer)
  have hd : countIn R (free u v)≤UsesColors c := by
    rw [←repSize hf.full]
    exact monoSize (fun _ h => h.1)
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨μ,hμ⟩ := Nat.exists_eq_add_of_le (countCap R B)
  have hz : μ+countIn R B=chooseTwo (card B) := by omega
  have ⟨hl,hr⟩ := h.offPrice a rfl rfl hz
  refine ⟨ξ,m,D,μ,⟨hq,hb,hv.flag,hk,hw',h₁,h₂,?_,hI,by omega,?_,cardMono a.retain,
    ?_,hl,hr,?_,?_⟩,hz⟩
  · have ht := hv.localPrice hf.toReserved
    rw [hD,Nat.add_mul,Nat.add_assoc (countIn R (free u v)),Nat.add_mul] at ht
    omega
  · unfold retainP at hu;omega
  · have hh := peelCount a.outer a.control
    rw [show card L-card B=m by omega] at hh;omega
  · intro hp
    obtain ⟨x,hx,ho,hj⟩ := a.control L a.outer (fun _ h => h) (by omega)
    have hx' : outside U x := fun h => ho (a.retain x h)
    have h₅ := hf.price hx' (hg.1 _ hx)
    rw [restrictDegree hg.1 (compClosed hg) hx] at h₅
    obtain ⟨y,hy⟩ := cardPos (S:=U) (by omega)
    have := adjacentToSome hg.2.1 hx (ht _ hy) (fun h => hx' (h.symm ▸ hy))
    omega
  apply allCharged
  intro i hi
  have h₅ := hf.price (show outside U i from fun h => hi.2 (ht _ h)) hi.1
  rw [restrictDegree (show inside (diffV (free u v) L) (free u v) from fun _ h => h.1)
    (diffClosed hg) hi] at h₅
  omega

end CoreJoin

end
end MixedForest
