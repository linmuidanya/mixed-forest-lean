import MixedForest.EvenPlan

/-! # Reading the actual links out of the two-vertex row construction -/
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


variable {V O D₀ J₀ : VSet n}
variable {R₀ : Pin n → Pin n → Prop} {Dₛ Zₛ : List (Pin n)}

open Pin

theorem Matched.pull {α : Type} {V : List α} {E : α → α → Prop} {a : α}
    (h : Matched E V) (hs : ∀ i j,E i j → E j i) (ha : a∈V) :
    ∃ b W, V.Perm (a::b::W) ∧ E a b ∧ Matched E W := by
  have hp := List.perm_cons_erase ha
  obtain ⟨b,W,hW,hb,hg⟩ := (h.perm hp).front hs
  exact ⟨b,W,hp.trans (hW.cons a),hb,hg⟩

theorem fourRemain {α : Type} {V R L : List α} {a b c d : α}
    (hn : V.Nodup) (hp : V.Perm (a::b::c::d::R)) (hd : L.Nodup)
    (hm : ∀ x,x∈L ↔ x∈V ∧ x≠a ∧ x≠b ∧ x≠c ∧ x≠d) :
    R.Perm L := by
  have he := hp.nodup_iff.mp hn
  simp only [List.nodup_cons,List.mem_cons] at he
  apply (List.perm_ext_iff_of_nodup he.2.2.2.2 hd).mpr
  intro x
  rw [hm,hp.mem_iff]
  simp only [List.mem_cons];grind

theorem takeArm (h : Matched (port G f) (board U T S S)) (hi : T i) :
    ∃ x y,U x ∧ shared G S x (f i) y ∧
      Matched (port G f) (board (without U x) (without T i) (without S y) (without S y)) := by
  obtain ⟨a,B,hB,hp,hb⟩ := h.pull portSym (inArm.mpr hi)
  cases a <;> simp only [port] at hp
  rename_i y
  have hy := inRight.mp (hB.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hz := hB.mem_iff.mp (inLeft.mpr hy)
  simp only [List.mem_cons,reduceCtorEq,false_or] at hz
  obtain ⟨a,O,hO,he,ho⟩ := hb.pull portSym hz
  have hw := hB.trans ((hO.cons _).cons _)
  have ha := hw.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  cases a <;> simp only [port] at he
  case right z =>
    subst z
    have := hw.nodup_iff.mp (boardNd ..);simp at this
  rename_i x
  refine ⟨x,y,inTip.mp ha,⟨⟨hy,he⟩,⟨hy,hp⟩⟩,ho.perm (fourRemain (boardNd ..) hw (boardNd ..) ?_)⟩
  intro a;cases a <;> simp [without] <;> grind

theorem takePairLeft (ht : card T=0) (h : Matched (port G f) (board U T S S)) (hi : U i) :
    ∃ x y,without U i x ∧ shared G S i x y ∧
      Matched (port G f) (board (without (without U i) x) T (without S y) (without S y)) := by
  obtain ⟨a,B,hB,hp,hb⟩ := h.pull portSym (inTip.mpr hi)
  have take (y : Fin n) (j : Pin n) (he : j∈B) (hy : S y) (ha : adj G i y)
      (hpair : a=left y ∧ j=right y ∨ a=right y ∧ j=left y) :
      ∃ x y,without U i x ∧ shared G S i x y ∧
      Matched (port G f) (board (without (without U i) x) T (without S y) (without S y)) := by
    obtain ⟨b,O,hO,hEdge,ho⟩ := hb.pull portSym he
    have hw := hB.trans ((hO.cons _).cons _)
    have h₁ := hw.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have h₂ := hw.nodup_iff.mp (boardNd ..)
    simp only [List.nodup_cons,List.mem_cons] at h₂
    have : ∃ x,b=tip x ∧ adj G x y := by
      cases b with
      | arm x => have := removeOneCard (inArm.mp h₁);omega
      | tip x => exact ⟨x,rfl,by rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact hEdge⟩
      | left x | right x =>
        rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [port] at hEdge <;> grind
    obtain ⟨x,rfl,he'⟩ := this
    refine ⟨x,y,⟨inTip.mp h₁,by grind⟩,⟨⟨hy,ha⟩,⟨hy,he'⟩⟩,
      ho.perm (fourRemain (boardNd ..) hw (boardNd ..) ?_)⟩
    intro b;rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> simp [without] <;> grind
  have ha := hB.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases a with
  | tip _ | arm _ => exact False.elim hp
  | left y =>
    have hy := inLeft.mp ha
    have hh := hB.mem_iff.mp (inRight.mpr hy)
    exact take y (right y) (by simpa using hh) hy hp (.inl ⟨rfl,rfl⟩)
  | right y =>
    have hy := inRight.mp ha
    have hh := hB.mem_iff.mp (inLeft.mpr hy)
    exact take y (left y) (by simpa using hh) hy hp (.inr ⟨rfl,rfl⟩)

end
end MixedForest
