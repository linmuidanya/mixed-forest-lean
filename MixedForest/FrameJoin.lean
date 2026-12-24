import MixedForest.Frames

/-! # Converting a pair of terminals into the next ordinary component -/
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

def frameLabels (Z V : VSet n) (P : WalkList n) := unionV Z (unionV V (verts P))

theorem frameJoin (ha : apart A S) (hv : inside V A) (hp : (P++Q).Nodup)
    (hi : inside (verts (P++Q)) A) (hd : apart V (verts (P++Q))) (hz : apart Z A)
    (ht : Z z) (hx : V x) (hy : without V x y)
    (hw : inside X W) (he : Wired G U (diffV W X) (x::P++[y]))
    (hr : Planned G A S U X (frameLabels (without Z z) (without (without V x) y) Q)
      (emptyRows n) F (Q.length+3*F.length) (2*F.length)) :
    Planned G A S U W (frameLabels Z V (P++Q)) (emptyRows n) ((2*P.length+5)::F)
      ((P++Q).length+3*((2*P.length+5)::F).length) (2*((2*P.length+5)::F).length) := by
  have h₁ := (List.nodup_append.mp hp).1
  have hv' (i) (h : V i) : i∉P ∧ i∉Q := ⟨fun hi => hd i h (List.mem_append_left _ hi),
    fun hi => hd i h (List.mem_append_right _ hi)⟩
  have h₂ := hv' x hx
  have h₃ := hv' y hy.1
  have hn : (x::P++[y]).Nodup := by
    simp only [List.cons_append,List.nodup_cons,List.mem_append,List.mem_singleton]
    exact ⟨fun h => h.elim h₂.1 (Ne.symm hy.2),List.nodup_append.mpr
      ⟨h₁,by simp,fun i h j hj he => h₃.1 ((List.mem_singleton.mp hj) ▸ (he ▸ h))⟩⟩
  have he' : inside (verts (x::P++[y])) A := by
    intro i hh
    simp only [verts,List.mem_append,List.mem_cons] at hh
    have hh' (i) (h : i∈P) : A i := hi i (List.mem_append_left _ h)
    have := hv x hx;have := hv y hy.1;grind
  have hs := plannedOdd ha hn he' (hz _ ht) rfl
    (show (x::P++[y]).getLast?=some y from List.getLast?_concat) (Ne.symm hy.2) he
  have hj : apart (verts (z::(x::P++[y]))) (frameLabels (without Z z) (without (without V x) y) Q) := by
    have h₄ : ∀ i∈P,¬V i ∧ ¬Z i ∧ i∉Q := by
      intro i hh
      exact ⟨fun h => (hv' i h).1 hh,fun h => hz i h (hi _ (List.mem_append_left _ hh)),
        fun h => appendApart hp i hh h⟩
    have h₅ : ¬V z := fun h => hz z ht (hv z h)
    have h₆ : z∉Q := fun h => hz z ht (hi _ (List.mem_append_right _ h))
    have h₇ : ¬Z x := fun h => hz _ h (hv _ hx)
    have h₈ : ¬Z y := fun h => hz _ h (hv _ hy.1)
    simp only [apart,verts,List.mem_cons,List.mem_append,frameLabels,unionV,without]
    grind
  have a := Planned.addEmpty ha hs hr (fun i h => h.2) hj
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_append,List.length_nil] at a ⊢
  rw [show 2*(P.length+1+(0+1))+1=2*P.length+5 by omega,
    show P.length+1+(0+1)+1+(Q.length+3*F.length)=P.length+Q.length+3*(F.length+1) by omega,
    show 2+2*F.length=2*(F.length+1) by omega] at a
  apply a.change (fun i h => h.elim (fun hx => hx.1) (hw i))
  have hvh := hy.1
  simp only [inside,verts,List.mem_cons,List.mem_append,frameLabels,unionV,without]
  grind

end
end MixedForest
