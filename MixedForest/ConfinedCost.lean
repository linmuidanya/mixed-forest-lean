import MixedForest.SmallRates

/-! # Surplus of usable rows on a marked board -/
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

theorem twoRatesLower (hj : t≤s+a) (hb : a≤b) (ha : q≤a) :
    π*t+(2*k-π)*q≤π*s+2*k*a+(π-2*k)*b := by
  by_cases hh : 2*k≤π
  · have := billLower (π:=π) (k:=k) hj hb
    rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul];omega
  have h := Nat.mul_le_mul_left π hj
  rw [Nat.mul_add] at h
  have h' := Nat.mul_le_mul_left (2*k-π) ha
  have hr : π*a+(2*k-π)*a=2*k*a := by
    rw [←Nat.add_mul, Nat.add_sub_of_le (by omega)]
  omega


namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem billDenied (hp : 1≤p) (ht : Trimmed G H ν)
    (hf : billPass n q b η C.length d p w m ℓ τ ν σ)
    (hm : ∀ i,W i → ¬highRow G (verts C) i → 4*card (into H (verts C) i)≤ℓ)
    (hc : Confined G C A I B W) (hs : C.length+2<3*p)
    (hy : inside Y (outside (verts C)))
    (hx : ∀ i,W i → Y i → card (into H (verts C) i)+confinedRate q C.length p w m≤p)
    (hy' : inside Y₀ (middleRows I B))
    (hx' : ∀ i,Y₀ i → card (into H A i)+rowNeed (p+q) (2*q) m≤p)
    (hh : n-C.length+(p-w)+1+σ≤card Y+card Y₀+m+τ)
    (hb : σ=1 → p-w+2-m≤card Y₀) : False := by
  unfold billPass at hf;dsimp only at hf
  have ha := h.pricedRows hf.1 ht.1 hm (.inl rfl)
    (fun _ _ hi hj he _ => h.pairOfRows hc hs hi hj he) hy hx
  have hz := h.trace.regularBillOf ht.1 hy' (k:=regularRate q C.length p w m) (by
    intro i hi
    have hv := h.trace.centralLoss ht.1 (hy' i hi)
    have := hx' i hi
    have := h.trace.counts
    have := cardMono (show inside (into H (depths C A I B) i) (depths C A I B)
      from fun _ h => h.1)
    have hg := Nat.le_trans (fewerInto (diffV (verts C) I) i ht.1)
      (Nat.le_trans (intoMono G i (diff_in _ _))
        (h.trace.cost.regular i (hy' _ hi).1 (hy' _ hi).2))
    unfold regularRate;omega)
  have hd := h.singleBill hp ht ha hz
  rw [←Nat.mul_assoc 2 (regularRate q C.length p w m)] at hd
  have hu := cardMono hy'
  have := h.trace.sharedCount
  apply Nat.not_lt_of_ge _ hf.2
  apply Nat.le_trans (twoRatesLower (s:=card Y) (a:=card Y₀)
    (b:=p-w) (k:=regularRate q C.length p w m)
    (by omega) (by omega) (by split;exact hb ‹_›;omega))
  exact Nat.add_le_add_right hd _
end Scene

namespace LastScene
variable (h : LastScene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem spareConfined (hp : p=b+1) : Confined G C A I B W := by
  obtain ⟨hh,hs,hn,ha,_⟩ := (h.spareTable hp).1
  rcases ha with he|⟨he,hw,hq,hd,h'⟩
  · exact h.confinedAtZero he
  exact h.closeFour (by omega) he hw hq hd hn h'

theorem spareClear (hp : p=b+1) (hd : 2*p<C.length)
    (hs : inside (regularPool C I B) V) : Roomy G A V (p+q) (2*q) := by
  apply Classical.byContradiction;intro hn
  obtain ⟨⟨hh,hc,_⟩,ht⟩ := h.spareTable hp
  have he : within (regularPool C I B) V=regularPool C I B := by
    funext i;apply propext;exact ⟨And.left,fun h => ⟨h,hs i h⟩⟩
  obtain ⟨j,Y,Y₀,hj,hj',hy,hy',_,_,hl,hg⟩ :=
    h.trace.roomLoss (τ:=0) hn (by rw [he,h.trace.poolSize];omega)
  have ha := ht j hj hj'
  rw [billOne,ite_eq_left hd] at ha
  have hu := h.spareConfined hp
  exact h.billDenied (by omega) (wholeTrim G) ha (h.lightNormal (wholeTrim G))
    hu hc hy (fun i hi hi' => h.nonanchorLow hu (fun _ h => h) hi (hg i (.inl hi')))
    hy' (fun i hi => hg i (.inr hi)) (by omega) (by omega)

theorem spareFull (hp : p=b+1) (hd : C.length=2*p)
    (ht : Trimmed G H 1) (hv : V x)
    (he : n-C.length+(p-w) ≤ card (within (regularPool C I B) V)+2)
    (ho : card V+2=n-p) (hr : inside (middleRows I B) V)
    (hz : ∀i,W i → ¬highRow G (verts C) i → ∃z,W z ∧ ¬V z ∧ ¬highRow G (verts C) z) :
    Roomy H A V (p+q) (2*q) := by
  apply Classical.byContradiction;intro hn
  obtain ⟨⟨hh,hc,_⟩,hT⟩ := h.spareTable hp
  have hs := h.spareConfined hp
  obtain ⟨j,Y,Y₀,hj,hj',hy,hy',hyV,_,hl,hg⟩ := h.trace.roomLoss hn he
  have ha := hT j hj hj'
  rw [billOne,ite_eq_right (by omega)] at ha
  have ha' : ∀i,W i → Y i → card (into H (verts C) i)+confinedRate q C.length p w j≤p :=
    fun i hi hi' => h.nonanchorLow hs ht.1 hi (hg i (.inl hi'))
  rcases ha with ha|⟨ha,h₁,h₂⟩
  · exact h.billDenied (by omega) ht ha (h.lightNormal ht) hs hc hy ha'
      hy' (fun i hi => hg i (.inr hi)) (by omega) (by omega)
  by_cases hx : ∃i,W i ∧ ¬highRow G (verts C) i
  · obtain ⟨i,hi,hi'⟩ := hx
    obtain ⟨z,hz,hz',hz''⟩ := hz i hi hi'
    have hY : ¬ Y z := fun h => hz' (hyV z h)
    have hX : ¬ Y x := by
      intro hh'
      have hf : card (into G A x)=p := by
        have hh : into G A x=A := insideEq (fun _ h => h.1) (by
          apply cardMono;intro i h';exact ⟨h',((h.trace.anchor ▸ h' : into G (verts C) x i)).2⟩)
        rw [hh,h.trace.cost.marks]
      have := trimDegree ht A x
      have := hg x (.inl hh')
      unfold rowNeed at *;omega
    have h' := h.lengths
    have hr' : apart (plusRoot Y x) (middleRows I B) := by
      rintro i (rfl|hi) h'
      · exact h.trace.out (h.trace.cost.inI _ h'.1)
      exact hy i hi (h.trace.cost.inI _ h'.1)
    have h₂' := cardMono (onUnion (show inside (plusRoot Y x) V
      from fun _ h => h.elim (fun e => e.symm ▸ hv) (hyV _)) hr)
    rw [sizeDisjoint hr',rootedCard hX] at h₂'
    have := h.trace.sharedCount
    refine h.billDenied (Y:=plusRoot Y z) (by omega) ht h₂ (h.lightNormal ht)
      hs hc ?_ ?_ hy' (fun i hi => hg i (.inr hi)) (by rw [rootedCard hY];omega)
      (by intro;omega)
    · rintro i (rfl|hi)
      · exact h.separation _ hz
      exact hy i hi
    rintro i hi (rfl|hi')
    · have := h.lightNormal ht _ hz hz'';omega
    exact ha' i hi hi'
  exact h.billDenied (by omega) ht ha
    (fun i hi hi' => (hx ⟨i,hi,hi'⟩).elim) hs hc hy ha'
      hy' (fun i hi => hg i (.inr hi)) (by omega) (by omega)
end LastScene

end
end MixedForest
