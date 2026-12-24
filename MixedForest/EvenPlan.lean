import MixedForest.HubRing

/-! # Attaching a literal even prefix to a prescribed entrance -/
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

theorem Planned.real (h : Packs G K F) : Planned G A S U W Z K F 0 0 := by
  refine ⟨emptyRows n,id,fun _ h => False.elim h,fun _ h => False.elim h,
    fun i j _ _ h => h,fun _ h => False.elim h,emptyRowsCard n,Nat.zero_le _,
    ⟨id,fun _ _ _ _ h => h,fun _ h => False.elim h.1⟩,
    fun _ _ => h.mono (fun _ h => .inl h)⟩

theorem plannedNil : Planned G A S U W Z K [] 0 0 := by
  exact .real ⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩

theorem plannedEven (ha : apart A S) (hd : P.Nodup) (hi : inside (verts P) A)
    (hz : ¬A z) (hw : Wired G U W P)
    (hp : pathOn G K Q) (hk : apart K (unionV A S))
    (he : P≠[] → ∃ x y,Q.getLast?=some x ∧ P.head?=some y ∧ adj G x y) :
    Planned G A S U W (verts (z::P)) K [Q.length+2*P.length] P.length 0 := by
  by_cases h₀ : P=[]
  · subst P;exact .real (Packs.single hp (by simp))
  obtain ⟨x,y,hx,hy,hxy⟩ := he h₀
  obtain ⟨f,hf⟩ := hubRing hd (show z∉P from fun h => hz (hi _ h)) h₀
  have hv : inside (verts P) (verts (z::P)) := fun _ h => List.mem_cons_of_mem _ h
  refine ⟨verts P,f,hv,fun i h => (hf.loc i (hv _ h)).1,
    fun i j h h' => hf.distinct i j (hv i h) (hv j h'),fun i h => hf.regular hi i (hv i h),
    cardList hd,Nat.zero_le _,hf.centers hz hw hv,?_⟩
  intro g hg
  have h₁ := hg.weaveOn ha (fun _ h => h) hi hf.order.drop hd h₀
  have h₂ : apart K (usedRows A g P) := fun i h h' => hk i h (anchorsUsedIn hg i h')
  exact Packs.single (joinedPath hp h₁ hx ((weaveHead g P).trans hy) hxy h₂
    (fun _ h => .inl h) (fun _ h => .inr h)) (by rw [List.length_append,weaveLength])

theorem Planned.perm (h : Planned G A S U W Z K F m k) (he : F.Perm J) :
    Planned G A S U W Z K J m k := by
  obtain ⟨I,f,hf⟩ := h
  exact ⟨I,f,{ hf with pack := fun g hg => (hf.pack g hg).perm he }⟩

theorem Planned.change (h : Planned G A S U W Z K F m k)
    (hw : inside W V) (hz : inside Z X) :
    Planned G A S U V X K F m k := h.enlarge hw hz (fun _ h => h)

theorem Planned.addEmpty (ha : apart A S) (h : Planned G A S U W Z (emptyRows n) F m k)
    (h' : Planned G A S U V X (emptyRows n) J p t) (hw : apart W V) (hz : apart Z X) :
    Planned G A S U (unionV W V) (unionV Z X) (emptyRows n) (F++J) (m+p) (k+t) := by
  exact (Planned.append ha h h' hw hz (fun i h => False.elim h)
    (fun _ h => False.elim (h.elim id id))).enlarge (fun _ h => h) (fun _ h => h)
      (fun _ h => h.elim id id)

end
end MixedForest
