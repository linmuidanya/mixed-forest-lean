import MixedForest.CycleAverage

/-! # Joining three outside vertices without changing any component order -/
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

theorem dressHead (hp : pathOn G S P) (hx : S x) (ho : x∉P)
    (ha : P.head?=some i) (hi : adj G x i) (hk : 0<k) (hl : k<P.length)
    (hh : ∀ T,pathOn G T (P.drop k) → (∀ y,S y → y∉P → y≠x → T y) →
      Packs G T F) :
    Packs G S ((k+1)::F) := by
  let Q := P.take k
  let T := diffV S (verts (x::Q))
  have hd : pathOn G S (Q++P.drop k) := by simpa [Q] using hp
  have hn : Q≠[] := by
    intro h;have hh := congrArg List.length h
    simp only [Q,List.length_take,List.length_nil] at hh; omega
  have hr : P.drop k≠[] := by
    intro h;have hh := congrArg List.length h
    simp at hh; omega
  have hz : pathOn G S (x::Q) := pathPrepend (vinePrefix hd hn)
    (by rw [show Q=P.take k from rfl,List.head?_take,ite_eq_right (by omega),ha]) hi hx (fun h => ho (List.mem_of_mem_take h))
  have hh' := kpRight hd hr
  have ht : pathOn G T (P.drop k) := by
    refine ⟨hr,hh'.2.1,?_,hh'.2.2.2⟩
    intro y hy
    refine ⟨hh'.2.2.1 y hy,?_⟩
    intro h
    rcases List.mem_cons.mp h with rfl|hh
    · exact ho (List.mem_of_mem_drop hy)
    exact (List.nodup_append.mp hd.2.1).2.2 _ hh _ hy rfl
  have hc := hh T ht (by
    intro y hy hn he
    refine ⟨hy,?_⟩
    intro h
    exact hn (List.mem_of_mem_take ((List.mem_cons.mp h).resolve_left he)))
  have ha' := Packs.cons (exactSupport hz) (k:=k+1)
    (by simp [Q,Nat.min_eq_left (by omega : k≤P.length)]) hc (cutApart _ _)
  exact ha'.mono (fun y h => h.elim (hz.2.2.1 _) (fun h => h.1))

theorem dressThree (hp : pathOn G S P) (hx : S x) (hy : S y) (hz : S z)
    (h₁ : x∉P) (h₂ : y∉P) (h₃ : z∉P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h₄ : P.head?=some i) (h₅ : P[a]?=some j) (h₆ : P[a+r]?=some v)
    (hi : adj G x i) (hj : adj G y j) (hv : adj G z v)
    (ha : 0<a) (hr : 0<r) (hk : 0<k)
    (hl : P.length=a+r+k+F.sum) (hf : 0<F.sum) :
    Packs G S ((a+1)::(r+1)::(k+1)::F) := by
  apply dressHead hp hx h₁ h₄ hi ha (by omega)
  intro T ht hu
  apply dressHead ht (hu _ hy h₂ hxy.symm) (fun h => h₂ (List.mem_of_mem_drop h))
    (by rw [List.head?_drop,h₅]) hj hr (by rw [List.length_drop];omega)
  intro U hv' hu'
  apply dressHead hv' (hu' _ (hu _ hz h₃ hxz.symm)
    (fun h => h₃ (List.mem_of_mem_drop h)) hyz.symm)
    (fun h => h₃ (List.mem_of_mem_drop (List.mem_of_mem_drop h)))
    (by rw [List.head?_drop,List.getElem?_drop,h₆]) hv hk
    (by simp only [List.length_drop];omega)
  intro V h' _
  exact Packs.cut h' (by simp only [List.length_drop];omega)


theorem leadingOdds (hf : IsMixed F) (hs : atLeastFour F) (ht : 3≤oddCount F) :
    ∃ a r k J, F.Perm ((a+1)::(r+1)::(k+1)::J) ∧ 0<a ∧ 0<r ∧ 0<k ∧
      a%2=0 ∧ r%2=0 ∧ 0<J.sum := by
  obtain ⟨K,hp,hK⟩ := turnOdds F
  generalize oddCount F=σ at hK ht
  have h : ∃ i, i∈K ∧ i%2=0 := by
    obtain ⟨i,hi,he⟩ := hf.2.2
    exact ⟨i,hp.mem_iff.mp hi,he⟩
  obtain ⟨d,rfl⟩ : ∃ d,σ=d+1+1+1 := ⟨σ-3,by omega⟩
  cases hK with
  | more h₁ hK =>
    cases hK with
    | more h₂ hK =>
      cases hK with
      | @more J k q h₃ hK =>
        rename_i a r
        have h₄ (i) (hi : i∈a::r::k::J) : 4≤i := hs _ (hp.mem_iff.mpr hi)
        have := h₄ a (by simp)
        have := h₄ r (by simp)
        have := h₄ k (by simp)
        obtain ⟨i,hi,he⟩ := h
        have := h₄ i hi
        simp only [List.mem_cons] at hi
        have hu : 0<J.sum := by
          rcases hi with rfl|rfl|rfl|hi
          · omega
          · omega
          · omega
          have hh := List.Perm.sum_nat (List.perm_cons_erase hi)
          rw [List.sum_cons] at hh;omega
        refine ⟨a-1,r-1,k-1,J,?_,by omega,by omega,by omega,by omega,by omega,hu⟩
        rw [Nat.sub_add_cancel (by omega : 1≤a),Nat.sub_add_cancel (by omega : 1≤r),
          Nat.sub_add_cancel (by omega : 1≤k)]
        exact hp


theorem rotateOddBlocks (hf : IsMixed F) (ht : atLeastFour F) (h₃ : 3≤oddCount F)
    (h : Orbit G (allV n) C f) (hl : C.length+3=F.sum)
    (ha : inside A (verts C)) (hs : ∀ i,A i → ¬A (f i)) (he : C.length≤2*card A)
    (hh : apart A W) (ho : apart W (verts C)) (hw : 4≤card W)
    (hx : ∀ i,A i → ∃ x,W x ∧ adj G x i)
    (hp : 3*holes G A W<2*card A*(card W-1)) : Packs G (allV n) F := by
  obtain ⟨a,r,k,J,hp',ha',hr,hk,h₀,h₁,hJ⟩ := leadingOdds hf ht h₃
  obtain ⟨i,y,z,v,hi,hy,hz,hv,hy',hz',hv',h₄,h₅,h₆⟩ :=
    rotatedStarts hh (h.evenTurn ha hs he h₀)
      (h.evenTurn (k:=a+r) ha hs he (by omega)) hw hx hp
  obtain ⟨P,hP,he'⟩ := h.top (ha _ hi)
  have hu := perm_total hp'
  simp only [List.sum_cons] at hu
  have hm := he'.length_eq
  rw [List.length_cons] at hm
  refine Packs.perm ?_ hp'.symm
  exact dressThree (openCycle hP.best.1).1 trivial trivial trivial
    (fun hn => ho _ hy (he'.mem_iff.mpr hn))
    (fun hn => ho _ hz (he'.mem_iff.mpr hn))
    (fun hn => ho _ hv (he'.mem_iff.mpr hn))
    h₄ h₅ h₆ rfl
    (Orbit.turnAt (i:=i) (H₀:=[]) (P:=P) (k:=a) hP (by omega))
    (Orbit.turnAt (i:=i) (H₀:=[]) (P:=P) (k:=a+r) hP (by omega))
    hy' hz' hv' ha' hr hk (by rw [List.length_cons];omega) hJ

end
end MixedForest
