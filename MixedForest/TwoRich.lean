import MixedForest.ThresholdContact

/-! # Disjoint exterior edges at high-contact vertices -/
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

theorem lengthsSix (h : ∀ i∈F,6≤i) : 3*F.length≤matchingBudget F := by
  induction F with
  | nil => simp
  | cons i F ih =>
    have := h i (by simp)
    have := ih (fun j hj => h j (by simp [hj]))
    rw [List.length_cons,matchingBudget];omega

theorem NoPairCase.five (h : NoPairCase c F q b η) (hb : b<3*q) : 5∈F := by
  apply Classical.byContradiction;intro hn
  obtain ⟨E,O,hp,_,ho,_,hO,hE⟩ := splitParity F
  have hx := lengthsSix (F:=O) (by
    intro i hi
    have h₀ := hp.mem_iff.mpr (List.mem_append_right E hi)
    have := h.sizes _ h₀
    have := ho i hi
    have : i≠5 := fun e => hn (e ▸ h₀)
    omega)
  have hv := fourBudget (F:=E) (fun i hi => h.sizes _ (hp.mem_iff.mpr (List.mem_append_left O hi)))
  have := hp.length_eq
  rw [List.length_append] at this
  have := count_components F;have := count_even_pos.mpr h.mixed.2.2
  have := h.budget;have := h.odds;omega

theorem commonFive (h : Orbit G (allV n) C f) (hr : rep c R) (hi : subgraph G R)
    (hF : 5∈F) (hN : 5<F.sum) (hl : F.sum≤C.length+4)
    (hx : x∉C) (hy : y∉C) (hu : u∉C) (hv : v∉C)
    (he : adj G x y) (hf : adj G u v)
    (ha : i∈C) (h₁ : adj G x i) (h₂ : adj G u i) (ho : apart (verts [x,y]) (verts [u,v])) :
    HasRainbowCopy c F := by
  obtain ⟨P,hp,heq⟩ := h.top ha
  have hn := heq.length_eq
  rw [List.length_cons] at hn
  have hp' := (dcOpen hp.best.1).1
  have hi' := (List.nodup_cons.mp hp'.2.1)
  have hlk := (linkSplit (P:=[i]) (Q:=P) hp'.2.2.2).2
  have hQ : pathOn G (verts P) P :=
    ⟨List.ne_nil_of_length_pos (by omega),hi'.2,fun _ h => h,hlk⟩
  have h₃ : pathOn G (allV n) [x,i,u,v] :=
    path4 trivial trivial trivial trivial h₁ (adjSym h₂) hf
      (fun e => ho x (by simp [verts]) (by simp [verts,e]))
      (fun e => ho x (by simp [verts]) (by simp [verts,e]))
      (fun e => hv (e ▸ ha))
  have hp₅ := pathPrepend (y:=y) (x:=x) h₃ rfl (adjSym he) trivial (by
    have : y≠i := fun e => hy (e.symm ▸ ha)
    have hy' := ho y (by simp [verts])
    simp [verts] at hy'
    simp [Ne.symm (adjNe he),this,hy'])
  have hperm := List.perm_cons_erase hF
  have hsum : F.sum=5+(F.erase 5).sum := perm_total hperm
  have hpack := Packs.fromLong (F:=F.erase 5)
    (show hasPath R (verts P) P.length from ⟨_,pathLift hQ hi,rfl⟩) (by omega) (by omega)
  have har : apart (verts [y,x,i,u,v]) (verts P) := by
    intro j hj hj'
    have hj'' : j∈C := heq.mem_iff.mpr (List.mem_cons_of_mem i hj')
    simp [verts] at hj
    change j∈P at hj'
    grind
  exact ((Packs.cons (vertexSupport (pathLift hp₅ hi)) rfl hpack har).perm
    hperm.symm).rainbowCopy hr


theorem borderFour (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : y∉C) (hu : u∉C) (hv : v∉C)
    (he : adj G x y) (hf : adj G u v)
    (ha : i∈C) (h₁ : adj G x i) (h₂ : adj G u (f i)) (ho : apart (verts [x,y]) (verts [u,v])) :
    hasPath G (allV n) (C.length+4) := by
  obtain ⟨P,hp,heq⟩ := h.top ha
  cases P with
  | nil => have := hp.best.1.1;simp at this
  | cons j Q =>
    rw [hp.fromHead] at h₂
    have hr := reversedAtFirst hp.best.1
    have hl := kpJoin (path2 (S:=allV n) trivial trivial (adjSym he)) hr
      (u:=x) (v:=i) rfl rfl h₁ (by
        intro z hz hz'
        have ht := heq.mem_iff.mpr (show z∈i::j::Q by
          simpa only [verts,List.mem_cons,List.mem_reverse] using hz')
        simp [verts] at hz;grind)
    have ht := kpJoin hl (path2 (S:=allV n) trivial trivial hf)
      (u:=j) (v:=u) (by
        rw [List.getLast?_append,List.getLast?_cons_of_ne_nil (by simp),List.getLast?_reverse]
        rfl) rfl (adjSym h₂) (by
          intro z hz hz'
          rcases List.mem_append.mp hz with h|h
          · exact ho _ (by simpa [verts,or_comm] using h) hz'
          have hw := heq.mem_iff.mpr (show z∈i::j::Q by
            simpa only [verts,List.mem_cons,List.mem_reverse] using h)
          simp [verts] at hz';grind)
    exact ⟨_,ht,by simp [heq.length_eq]⟩

theorem Contour.noTwo (a₀ : Contour c F q b η 𝒯 G C R S W x f p d)
    (hb : b<3*q) (hd : d≤2) : sparseRich G (verts C) W := by
  rintro X Y hX hY hdis ⟨v,w,hv,hw,hvw,h₁⟩ ⟨u,z,hu,hz,huz,h₂⟩
  have ht := a₀.lengths
  have hn : 5<F.sum := by have := a₀.params;omega
  have hl : F.sum≤C.length+4 := by have := a₀.height;omega
  have hv' : v∉C := a₀.separation _ (hX _ hv)
  have hw' : w∉C := a₀.separation _ (hX _ hw)
  have hu' : u∉C := a₀.separation _ (hY _ hu)
  have hz' : z∉C := a₀.separation _ (hY _ hz)
  have ho : apart (verts [v,w]) (verts [u,z]) := by
    intro i hi hj
    exact hdis i (by simp [verts] at hi;grind) (by simp [verts] at hj;grind)
  let J := into G (verts C) v
  let K := into G (verts C) u
  have hA : apart J K := fun i hi hj => a₀.avoids
    (commonFive a₀.orbit a₀.lift.full a₀.lift.lift (a₀.toNoPairCase.five hb)
      hn hl hv' hw' hu' hz' hvw huz hi.1 hi.2 hj.2 ho)
  have hi : inside (unionV J K) (verts C) :=
    fun _ h => h.elim (fun h => h.1) (fun h => h.1)
  have hh : ¬hasPath G (allV n) (C.length+4) := by
    rintro ⟨P,hp,he⟩
    have := (noStringOf a₀.mixed a₀.avoids).short (by omega) a₀.repr.2.1 hp
    omega
  have hs := a₀.orbit.separated hi (by
    rintro i (h|h) (h'|h')
    · exact a₀.orbit.banNext (by omega) trivial hv' h h'.2
    · exact hh (borderFour a₀.orbit hv' hw' hu' hz' hvw huz h.1 h.2 h'.2 ho)
    · exact hh (borderFour a₀.orbit hu' hz' hv' hw' huz hvw h.1 h.2 h'.2
        (fun _ a b => ho _ b a))
    exact a₀.orbit.banNext (by omega) trivial hu' h h'.2)
  rw [sizeDisjoint hA] at hs
  unfold J K at hs
  unfold highRow at h₁ h₂
  omega

end
end MixedForest
