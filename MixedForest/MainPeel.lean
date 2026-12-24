import MixedForest.CoreJoin

/-! # Protecting the retained set during the second disintegration -/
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

variable {j₀ : Nat}

theorem reflectedCore (hc : connected G S) (hp : 4 ≤ p)
    (hn : p+1 ≤ card S) (hno : ¬hasPath G S (p+1)) :
    (∀ U, inside U S → (p-1)/2<card U → ∃ x, U x ∧ degreeIn G U x≤(p-1)/2) ∨
    ∃ B j, inside B S ∧ 1 ≤ j ∧ j ≤ (p-1)/2 ∧ card B + j = p ∧ peels G S B j := by
  obtain ⟨H,hg,hconn,hf,hs⟩ := saturate (coneSetTwo hc (by omega)) (coneSetCirc hno)
  rcases kopylovCore (by omega) hconn hf hs with h|⟨A,ha,hcl,hsize,hmax⟩
  · left
    intro U hu ht
    obtain ⟨z,hz,hd⟩ := h (coneSet U) (coneMono hu) (by rw [coneSetCard];omega)
    rcases hz with rfl | ⟨x,hx,rfl⟩
    · have := coneApexDegree hg U
      by_cases hh : card U = (p+2-1)/2
      · obtain ⟨x,hx⟩ := cardPos (S:=U) (by omega)
        have hle : degreeIn G U x ≤ card (without U x) :=
          cardMono (S:=neighbors (induced G U) x)
            (fun i ha => ⟨(indAdj.mp ha).2.2,(adjNe ha).symm⟩)
        have := removeOneCard hx
        exact ⟨x,hx,by omega⟩
      omega
    exact ⟨x,hx,by have := coneDegree hg hx;omega⟩
  have ha' := coneMaximal hg ha hcl hmax
  let B : VSet n := fun i => A i.castSucc
  have hb : inside B S := fun z h => coneSetCast.mp (ha _ h)
  have hlen : card B + 1 = card A := conePullCard A ha'
  have hmax' := saturatedCliqueBound (by omega) (by rw [coneSetCard];omega) hconn hf ha hcl
  let j := p - card B
  right
  refine ⟨B,j,hb,by unfold j;omega,by unfold j;omega,by unfold j;omega,?_⟩
  intro U hu ht hlt
  have hsub : inside A (coneSet U) := by
    intro i hi
    by_cases he : i = Fin.last n
    · exact .inl he
    obtain ⟨z,rfl⟩ := conePullVertex he
    exact coneSetCast.mpr (hu _ hi)
  obtain ⟨i,hi,hn',hi'⟩ := kopylovPeel (by omega) hconn hf hs ha hcl hmax
    hsub (coneMono ht) (by rw [coneSetCard];omega)
  rcases hi with rfl|⟨x,hx,rfl⟩
  · exact (hn' ha').elim
  refine ⟨x,hx,hn',?_⟩
  have := coneDegree hg hx
  unfold j
  omega

theorem peels.keeps (h : peels G S B j₀) (hb : inside B S)
    (hi : inside U S) (hd : ∀ x, U x → j₀<degreeIn G U x) :
    inside U B := by
  intro x hx
  apply Classical.byContradiction;intro hn
  have hh : inside B (unionV B U) := fun _ h => .inl h
  have hl : inside (unionV B U) S := fun i h => h.elim (hb i) (hi i)
  obtain ⟨y,hy,ho,he⟩ := h _ hh hl (cardStrict hh (.inr hx) hn)
  have ht := degreeMono (G:=G) (H:=G) (show inside U (unionV B U) from fun _ h => .inr h)
    (fun _ h _ => h) y
  have := hd _ (hy.resolve_left ho)
  omega

theorem chooseStrong (h : 1≤t) : chooseTwo t<chooseTwo (t+1) := by
  have := twiceChoose t
  have := twiceChoose (t+1)
  grind

structure MainPeel (R : Graph n) (U L B : VSet n) (k j₀ : Nat) : Prop where
  retain : inside U B
  outer : inside B L
  sum : card B+j₀=k
  control : peels R L B j₀
  large : B=L ∨ card B<card L

variable {s : Nat}
namespace CoreJoin
variable (h : CoreJoin c F q b η k s w G U W R L u v)
include h

theorem peel : ∃ B j₀, MainPeel R U L B k j₀ := by
  obtain ⟨hs,hle,hup,hp,_⟩ :=
    keptNumbers h.kept.many h.kept.budget h.kept.index h.kept.level
  have h₁ := h.kept.lower
  have h₂ := h.saved.contains
  by_cases hn : card L≤k
  · exact ⟨L,k-card L,h₂,fun _ h => h,by omega,
      fun _ _ h₁ h₂ => False.elim ((Nat.not_lt_of_ge (cardMono h₁)) h₂),.inl rfl⟩
  have hz : ¬hasPath R L (k+1) := by
    rintro ⟨P,hp,hl⟩;exact h.noLong ⟨P,pathWiden hp h.saved.part.1,hl⟩
  have hc := h.holdPrice
  have hm := chooseStrong (show 1≤retainP q-2 by omega)
  rw [show retainP q-2+1=retainP q-1 by omega] at hm
  obtain ⟨V,hV,hv,_,hd⟩ := richSet (G:=R) (S:=U) (s:=s) (P₀:=retainP q-1)
    (b:=s) (r:=0) (a:=0) rfl (by omega) (Nat.zero_le _) (by
      rw [show retainP q-1-1=retainP q-2 by omega];omega)
  have hi : inside V L := fun _ h => h₂ _ (hV _ h)
  have hk : (k-1)/2=s := by omega
  have hp₀ := reflectedCore h.saved.part.2.1 (by omega : 4≤k) (by omega) hz
  rw [hk] at hp₀
  rcases hp₀ with ha|⟨B,j₀,hb,hj,hj',he,hf⟩
  · obtain ⟨z,hz,hh⟩ := ha _ hi (by omega)
    have := hd z hz;omega
  have hV' := hf.keeps hb hi (fun i hh => by have := hd i hh;omega)
  have := cardMono hV'
  have hp' := hf.keeps hb h₂ (fun i hh => by have := h.holdDegree i hh;omega)
  exact ⟨B,j₀,hp',hb,he,hf,.inr (by omega)⟩

end CoreJoin

end
end MixedForest
