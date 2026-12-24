import MixedForest.OpenOrder

/-! # Counting the junctions of all shortened blocks -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


theorem splitAtNumber (h : k≤P.length) :
    ∃ L R : WalkList n, P=L++R ∧ L.length=k :=
  ⟨P.take k,P.drop k,(List.take_append_drop k P).symm,by rw [List.length_take];omega⟩

theorem Denied.inside (hd : Denied A (k::F) (P++Q)) (hl : P.length+2=k)
    (hs : Scattered A P) (hn : P.Nodup) (hk : 4≤k) :
    hits A P + (1-k%2) + 1 ≤ k/2 := by
  have he : ∀ z, P.head?=some z ∨ P.getLast?=some z → ¬A z :=
    hd [] k F rfl [] P Q rfl rfl hl
  obtain ⟨x,L,y,hP⟩ : ∃ (x : Fin n) (L : WalkList n) (y : Fin n), P=x::(L++[y]) := by
    cases P with
    | nil => simp at hl;omega
    | cons x P =>
      have hp : P≠[] := by intro h;subst P;simp at hl;omega
      exact ⟨x,P.dropLast,P.getLast hp,by rw [List.dropLast_concat_getLast hp]⟩
  subst P
  have hx := he x (.inl rfl)
  have hy := he y (.inr (by rw [List.getLast?_cons_of_ne_nil (by simp : L++[y]≠[]),List.getLast?_concat]))
  have h₁ := (hs.pieces (P:=[x]) (Q:=L++[y])).2.pieces.1
  have h₂ := h₁.half (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
  have hh : hits A (x::(L++[y]))=hits A L := by
    rw [show x::(L++[y])=[x]++(L++[y]) by rfl,hitsAppend,hitsAppend]
    simp [hits,hx,hy]
  simp only [List.length_cons,List.length_append,List.length_nil] at hl
  omega

theorem Denied.next (hd : Denied A (k::F) (P++Q)) (hl : P.length=k) :
    Denied A F Q := by
  intro I i J hF L U R hQ hL hU z hz
  exact hd (k::I) i J (by rw [hF];rfl) (P++L) U R
    (by simp [hQ,List.append_assoc]) (by simp [hl,hL]) hU z hz

theorem Denied.split (hd : Denied A (k::F) P) (hs : Scattered A P) (hn : P.Nodup)
    (hk : 4≤k) (hl : P.length+2=k+F.sum) :
    ∃ L R : WalkList n, P=L++R ∧ L.length+2=k ∧ R.length=F.sum ∧
      hits A L+(1-k%2)+1≤k/2 ∧
      (F≠[] → atLeastFour F →
        ∃ U V : WalkList n, R=U++V ∧ U.length=2 ∧ hits A U≤1 ∧
          Denied A F V ∧ Scattered A V ∧ V.Nodup ∧ V.length+2=F.sum) := by
  obtain ⟨L,R,rfl,he⟩ := splitAtNumber (P:=P) (k:=k-2) (by omega)
  rw [List.length_append] at hl
  refine ⟨L,R,rfl,by omega,by omega,
    hd.inside (by omega) hs.pieces.1 (List.nodup_append.mp hn).1 hk,?_⟩
  intro hF hi
  have h₁ := sumAtLeast hi
  have h₂ := List.length_pos_iff.mpr hF
  obtain ⟨U,V,rfl,hU⟩ := splitAtNumber (P:=R) (k:=2) (by omega)
  rw [List.length_append] at hl
  rw [←List.append_assoc] at hd
  have hv := hs.pieces.2.pieces
  have hu := List.nodup_append.mp (List.nodup_append.mp hn).2.1
  have := hv.1.half hu.1
  exact ⟨U,V,rfl,hU,by omega,hd.next (by rw [List.length_append];omega),hv.2,hu.2.1,by omega⟩

theorem Denied.cap {F : List Nat} {P : WalkList n}
    (hd : Denied A F P) (hs : Scattered A P) (hn : P.Nodup)
    (hi : atLeastFour F) (hl : P.length+2=F.sum) :
    hits A P+evenCount F+1≤matchingBudget F := by
  cases F with
  | nil => simp at hl
  | cons k F =>
    have hk := hi k (by simp)
    rw [List.sum_cons] at hl
    obtain ⟨L,R,rfl,_,hR,hL,ht⟩ := hd.split hs hn hk hl
    rw [hitsAppend,evenCount,matchingBudget]
    by_cases he : F=[]
    · subst F
      have : R=[] := List.eq_nil_of_length_eq_zero (by simpa using hR)
      simp [this,evenCount,matchingBudget,hits]
      simp [hits] at hL
      omega
    have hF : atLeastFour F := fun i h => hi _ (by simp [h])
    obtain ⟨U,V,rfl,_,hu,hv,hx,hy,hz⟩ := ht he hF
    have hh := hv.cap hx hy hF hz
    rw [hitsAppend]
    omega
termination_by F.length

theorem upperRimContact (hr : rep c G) (hf : IsMixed F) (hh : atLeastFour F)
    (ha : ¬HasRainbowCopy c F) (h : Orbit G (allV n) C f)
    (hx : x∉C) (hy : y∉C) (hne : x≠y)
    (hd : 2≤card (into G (verts C) x)) (hl : C.length+2=F.sum) :
    card (into G (verts C) x)+evenCount F+1≤matchingBudget F := by
  obtain ⟨H,P,hH,hP⟩ := openTail hr h.best.1 hx hy hne hd (by rw [hl];exact noStringOf hf ha)
  have he := hP.perm.length_eq
  have hi := (hP.both hH hx hy hl ha).1.cap (hP.scatter h hx)
    hP.hp.2.1 hh (by omega)
  have ht : card (into G (verts C) x) ≤ hits (into G (verts C) x) P := by
    apply lenSubset (distinctVertices _)
    intro v hv
    have he := vertexMem.mp hv
    exact List.mem_filter.mpr ⟨hP.perm.mem_iff.mp he.1,decide_eq_true he⟩
  omega

end
end MixedForest
