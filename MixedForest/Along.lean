import MixedForest.DemandPrice

/-! # Selecting the prescribed links inside one hub chain -/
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

def beside (P : WalkList n) (i j : Fin n) : Prop := ∃ L Q,P=L++i::j::Q

theorem beside.mem (h : beside P i j) : i∈P ∧ j∈P := by
  obtain ⟨R,Q,rfl⟩ := h
  simp

theorem beside.different (h : beside P i j) (hd : P.Nodup) : i≠j := by
  obtain ⟨R,Q,rfl⟩ := h
  have := (List.nodup_append.mp hd).2.1
  simp at this;grind

theorem beside.front (h : beside (x::P) i j) :
    (i=x ∧ P.head?=some j) ∨ beside P i j := by
  obtain ⟨L,Q,h⟩ := h
  cases L with
  | nil => simp at h;obtain ⟨rfl,rfl⟩ := h;exact .inl ⟨rfl,rfl⟩
  | cons z L => exact .inr ⟨_,_,(List.cons.inj h).2⟩

theorem beside.back (h : beside (P++[y]) i j) :
    (j=y ∧ P.getLast?=some i) ∨ beside P i j := by
  obtain ⟨L,Q,h⟩ := h
  by_cases he : Q=[]
  · subst Q
    rw [show L++[i,j]=(L++[i])++[j] by simp] at h
    obtain ⟨rfl,hz⟩ := List.append_inj h (by have := congrArg List.length h;simp at *;omega)
    exact .inl ⟨(List.cons.inj hz).1.symm,by simp⟩
  have hx : ∃ R z,Q=R++[z] := by
    cases hq : Q.reverse with
    | nil => simp at hq;contradiction
    | cons z R => exact ⟨R.reverse,z,by simpa using congrArg List.reverse hq⟩
  obtain ⟨R,z,rfl⟩ := hx
  rw [show L++i::j::(R++[z])=(L++i::j::R)++[z] by simp] at h
  have ha := List.append_inj h (by have := congrArg List.length h;simp at *;omega)
  exact .inr ⟨L,R,ha.1⟩

def wiredFrom (P : WalkList n) (U : VSet n) (i : Fin n) :=
  ∃ j,beside P i j ∧ (U i ∨ U j)

def Wired (G : Graph n) (U W : VSet n) (P : WalkList n) :=
  ∃ g,distinctOn g (wiredFrom P U) ∧
    ∀ i j, beside P i j → (U i ∨ U j) → shared G W i j (g i)

theorem wireNone (h : ∀ i j,beside P i j → (U i ∨ U j) → False) :
    Wired G U W P := by
  exact ⟨id, fun _ _ _ _ e => e,fun i j he hu => (h _ _ he hu).elim⟩

theorem wireOne (hx : shared G W i j x)
    (h : ∀ i' j',beside P i' j' → (U i' ∨ U j') → i'=i ∧ j'=j) :
    Wired G U W P := by
  refine ⟨fun _ => x,?_,?_⟩
  · rintro a b ⟨c,hc,he⟩ ⟨d,hd,hh⟩ _
    exact (h a c hc he).1.trans (h b d hd hh).1.symm
  intro a b hb hu
  obtain ⟨rfl,rfl⟩ := h a b hb hu;exact hx

theorem wireTwo (hx : shared G W i j x) (hy : shared G W u v y)
    (he : i≠u) (hn : x≠y)
    (h : ∀ a b,beside P a b → (U a ∨ U b) → (a=i ∧ b=j) ∨ (a=u ∧ b=v)) :
    Wired G U W P := by
  refine ⟨fun a => if a=i then x else y,?_,?_⟩
  · rintro a b ⟨c,hc,he⟩ ⟨d,hd,hh⟩ ha
    have := h a c hc he;have := h b d hd hh;grind
  intro a b hb hu
  rcases h a b hb hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa
  simpa [Ne.symm he]

theorem wireRest (ho : ∀ i∈P,¬U i)
    (hx : shared G W i j x) (hy : shared G W u v y)
    (he : i∉P) (hn : x≠y)
    (hf : P.head?=some j) (hl : P.getLast?=some u) :
    Wired G U W (i::P++[v]) := by
  apply wireTwo hx hy _ hn
  · intro a b hb hu
    rcases hb.front with ⟨h₁,h₂⟩|h₁
    · have he' : P≠[] := by rintro rfl;contradiction
      change (P++[v]).head?=some b at h₂
      rw [show (P++[v]).head?=P.head? by cases P <;> first | contradiction | rfl,hf] at h₂
      exact .inl ⟨h₁,(Option.some.inj h₂).symm⟩
    rcases h₁.back with ⟨h₃,h₄⟩|h₃
    · rw [hl] at h₄
      exact .inr ⟨(Option.some.inj h₄).symm,h₃⟩
    have hh := h₃.mem
    exact False.elim (hu.elim (ho _ hh.1) (ho _ hh.2))
  rintro rfl
  exact he (List.mem_of_getLast? hl)

end
end MixedForest
