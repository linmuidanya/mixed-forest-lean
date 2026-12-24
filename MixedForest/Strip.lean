import MixedForest.PriceTransfer

/-! # Necessary scalar conditions for an avoiding shorter cycle -/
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

variable {α β γ P₁ limit unit shift i₁ i₂ a₁ a₂ m₁ m₂ r₁ r₂ : Nat}

/-- All quantities are integers. The slack σ equals p times the outside order,
plus one, minus the actual exterior edge count. The quantity h₀ counts
edges on omitted indices in the minimizing cut. -/
structure Strip (n q b η ℓ d p w r E Γ Ω σ h₀ : Nat) : Prop where
  many : 7≤q
  long : 2*q≤b
  parity : η=1 ∨ η=0 ∧ 2*q+2≤b
  fits : 2*b+q+4≤n
  ceiling : 2*b*(n-ℓ)≤rimWidth q b η+2*b*d+2*b
  cycle : ℓ+d=2*b+q+2
  depth : 1≤d
  span : d≤q
  high : ℓ+2*(d+1)<4*p
  higher : 2≤d ∨ 3*q≤b → ℓ+3<3*p
  width : 2*p+w≤ℓ
  gaps : w≤p
  positive : 2*p<ℓ → 0<w
  norm : 10*(b-p)<3*(q+2-d)
  short : 5*q≤2*b → 50*(b-p)<11*(q+2-d)
  shorter : 8*q≤b → 10*(b-p)<q+2-d
  third : 3*(b-p)<q
  robust : 3*(ℓ-p-b)≤4*q+2
  price : payment q b η d p w σ 1
  sharp : 2≤d ∨ 3*q≤b → 1≤σ
  saved : payment q b η d p w (σ+chooseTwo (ℓ-p-b)) (1+chooseTwo (min w (ℓ-p-b))+h₀)
  first : E+h₀≤(ℓ-p-b)*r+Γ
  second : E≤coreTerms ℓ b p w (n-b)+Ω
  charge : 2*Ω+(d+5)≤(d+5)*(n-ℓ)
  base : 8*q+5<E
  across : ∀ {α β δ},Tariff ℓ d p w b 1 1 α β α δ →
    (δ=0 ∨ b<3*q ∧ d≤2) → α*Γ+β*(2+η) ≤ β*E+α*δ
  succPrice : ∀ {α β δ},Tariff ℓ d p w p 1 0 α β (α+β) δ →
    (δ=0 ∨ b<3*q ∧ d≤2) → α*Γ+β ≤ β*σ+(α+β)*δ
  bothPrice : ∀ {α β δ},Tariff ℓ d p w p 2 0 α β (α+β) δ →
    (δ=0 ∨ b<3*q ∧ d≤2) → α*Ω+β ≤ β*σ+(α+β)*δ
  obstruction : ¬OuterGates q b η (n-b-4) (advance n q b η) E r

theorem payment.toCut (h : payment q b η d p w (σ+missing G S) τ)
    (hv : card S=k) :
    payment q b η d p w (σ+chooseTwo k) (τ+countIn G S) := by
  have hl := missingEq G S
  rw [hv] at hl
  rw [←hl]
  unfold payment at *
  simp only at *
  grind

theorem Scene.forced (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
    (he : evenCount F≤2) (hq : 7≤q) :
    Strip n q b η C.length d p w r (countIn R (outside L)) (surcharge G R S W I)
      (surcharge G R S W (unionV I B)) (p*(n-C.length)+1-away R C)
      (countIn G (omitted C I L)) := by
  obtain ⟨_,hb,hη,hN,hn⟩ := h.params
  have ht := h.lengths
  have hm := h.high hq
  have hh := h.deficit hq (s:=q+2-d) (by omega)
  have hv := h.shallowExcess hq (δ:=1) (by omega)
  have hz : away R C+(p*(n-C.length)+1-away R C)=p*(n-C.length)+1 := by omega
  have hs := h.trace.counts
  have hi := h.profit h.trace.cost h.trace.breaks
    (U:=omitted C I L) (diff_in _ _) (Nat.le_of_eq hz)
  rw [h.indices] at hi
  refine ⟨hq,hb,hη,by omega,h.roundUp,ht.2.2.2.2.1,ht.1,ht.2.1,hm,h.higher hq,
    by omega,hs.2.2,h.trace.positive (by omega),hh.1,hh.2.1,hh.2.2.1,
    hh.2.2.2.1,hh.2.2.2.2.2,h.bound h.trace.cost h.trace.breaks (Nat.le_of_eq hz),
    ?_,hi.toCut h.indices,h.first,h.second (by omega),h.unweighted (by omega),
    ?_,?_,?_,?_,?_⟩
  · intro hd
    have := h.shallowExcess hq (δ:=0) (fun _ => hd)
    omega
  · apply Nat.lt_of_not_ge
    exact fun h' => h.toNoPairCase.cheap he hq h.lift.full h.cut.amount (Or.inl h')
  · intro α β δ ht hh;have := h.actualDegree ht hh;grind
  · intro α β δ ht hh
    have := h.byGamma ht hh
    have := congrArg (β*·) hz
    grind
  · intro α β δ ht hh
    have := h.byOmega ht hh
    have := congrArg (β*·) hz
    grind
  exact h.toNoPairCase.packTest he hq h.lift.full h.cut.amount h.cut.low

theorem ShortWindow.integerStrip (h : ShortWindow c F q b η 𝒯 G C)
    (he : evenCount F≤2) (hq : 7≤q) :
    ∃ d p w r E Γ Ω σ a₀,Strip n q b η C.length d p w r E Γ Ω σ a₀ := by
  obtain ⟨P,R,S,W,x,f,p,d,hP⟩ := h.arrange
  have hp : C.length=P.length :=
    Nat.le_antisymm (hP.best.2 _ h.best.1) (h.best.2 _ hP.best.1)
  obtain ⟨A,I,B,w,L,r,hs⟩ := hP.selectCut
  rw [hp]
  exact ⟨_,_,_,_,_,_,_,_,_,hs.forced he hq⟩

end
end MixedForest
