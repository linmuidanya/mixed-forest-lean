import MixedForest.ReadMatching

/-! # Ordering a chain with one possibly exceptional first hub -/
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

theorem takePrescribed (hx : A x) (h : 1≤k) (hk : k≤card A) :
    ∃ X,inside X A ∧ card X=k ∧ X x := by
  have := removeOneCard hx
  obtain ⟨T,ht,hh⟩ := smallerSet (A:=without A x) (k:=k-1) (by omega)
  refine ⟨plusRoot T x,?_,?_,.inl rfl⟩
  · rintro _ (rfl|hi)
    · exact hx
    exact (ht _ hi).1
  rw [rootedCard (show ¬T x from fun h => (ht _ h).2 rfl)]
  omega

def HasMate (G : Graph n) (W X : VSet n) (x : Fin n) : Prop :=
  ∃ y,X y ∧ ∃ r,shared G W x y r

theorem HasMate.more (h : HasMate G W X x) (hi : inside X Y) : HasMate G W Y x := by
  obtain ⟨y,hy,h'⟩ := h;exact ⟨_,hi _ hy,h'⟩

theorem wiredTail (hu : apart X U)
    (hp : U x → 0<card X → HasMate G W X x) :
    ∃ P, P.Nodup ∧ verts P = X ∧ Wired G U W (x::P) := by
  have hv : verts (roster X)=X := by funext x;apply propext;exact inRoster
  by_cases hh : U x ∧ 0<card X
  · obtain ⟨y,hy,z,hz⟩ := hp hh.1 hh.2
    let P := y::roster (without X y)
    have hd : P.Nodup := List.nodup_cons.mpr
      ⟨fun h => (inRoster.mp h).2 rfl,rosterNd _⟩
    have hf : verts P=X := by
      funext i;apply propext;simp [P,verts,without];grind
    refine ⟨P,hd,hf,wireOne hz ?_⟩
    intro i j h h'
    rcases h.front with ⟨h₁,h₂⟩|h₁
    · exact ⟨h₁,(Option.some.inj h₂).symm⟩
    obtain ⟨hi,hj⟩ := h₁.mem
    have ha : apart (verts P) U := by rwa [hf]
    exact False.elim (h'.elim (ha _ hi) (ha _ hj))
  refine ⟨_,rosterNd _,hv,wireNone ?_⟩
  intro i j h hh'
  have hg : ¬U j → U i := fun h => hh'.resolve_right h
  have hj : j∈roster X := by
    obtain ⟨L,Q,he⟩ := h
    cases L with
    | nil => simp at he;rw [he.2];simp
    | cons z L =>
      rw [(List.cons.inj he).2];simp
  have hi := hg (hu j (inRoster.mp hj))
  have hx : i=x := (List.mem_cons.mp h.mem.1).resolve_right
    (fun h => hu i (inRoster.mp h) hi)
  have := List.length_pos_of_mem hj
  exact hh ⟨hx ▸ hi,this⟩

def NearFirst (G : Graph n) (U W X : VSet n) : Prop :=
  (∀ i j,X i → X j → U i → U j → i=j) ∧
  (∀ i,X i → U i → 1<card X → HasMate G W (without X i) i)

theorem NearFirst.order (h : NearFirst G U W X) :
    ∃ P,P.Nodup ∧ verts P=X ∧ Wired G U W P ∧
      ∀ i∈P,U i → P.head?=some i := by
  by_cases hx : ∃ i,X i ∧ U i
  · obtain ⟨x,hx,hu⟩ := hx
    have hd : apart (without X x) U :=
      fun i hi he => hi.2 (h.1 i x hi.1 hx he hu)
    obtain ⟨P,hP,hv,hw⟩ := wiredTail (x:=x) hd
      (fun _ hh => h.2 x hx hu (by have := removeOneCard hx;omega))
    have he : ∀ i,i∈P ↔ X i ∧ i≠x := by intro i;change verts P i ↔ without X x i;rw [hv]
    refine ⟨_,List.nodup_cons.mpr ⟨fun h => ((he _).mp h).2 rfl,hP⟩,?_,hw,?_⟩
    · funext i;apply propext;simp only [verts,List.mem_cons,he];grind
    · intro i hi hui
      rcases List.mem_cons.mp hi with rfl|hi
      · rfl
      exact False.elim (hd i ((he i).mp hi) hui)
  refine ⟨roster X,rosterNd _,by funext i;apply propext;exact inRoster,wireNone ?_,?_⟩
  · intro i j he hh
    exact hh.elim (fun h => hx ⟨_,inRoster.mp he.mem.1,h⟩) (fun h => hx ⟨_,inRoster.mp he.mem.2,h⟩)
  exact fun i hi hu => False.elim (hx ⟨_,inRoster.mp hi,hu⟩)

end
end MixedForest
