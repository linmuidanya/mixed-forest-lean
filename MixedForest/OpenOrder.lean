import MixedForest.ColorOpen

/-! # Attaching an outside pair to a specified shortened block -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}

variable {C P Q : WalkList n} {A B U W X Y : VSet n} {𝒯 : Parts n}

variable {f g : Fin n → Fin n} {p w t : Nat} {i j z : Fin n}


variable {R' : WalkList n} {I : List Nat}

theorem Packs.segment (hp : linked G P) (hd : P.Nodup) (hl : P.length=F.sum) :
    Packs G (verts P) F := by
  obtain ⟨ps,hP,he,hg⟩ := cutPath F P hl
  refine ⟨ps,⟨hP,by rw [he];exact hd⟩,by rw [he]; exact fun _ h => h,?_⟩
  exact fun Q hQ e h => hp _ (hg e (List.mem_flatMap.mpr ⟨Q,hQ,h⟩))

theorem splitDifferent (h : (P++Q).Nodup) : apart (verts P) (verts Q) :=
  fun x hx hy => (List.nodup_append.mp h).2.2 x hx x hy rfl

theorem vertexSupport (h : pathOn G S P) : pathOn G (verts P) P :=
  ⟨h.1,h.2.1,fun _ h => h,h.2.2.2⟩

theorem pieceAround (hp : linked G (P++Q++R')) (hd : (P++Q++R').Nodup)
    (hl : P.length=I.sum) (hr : R'.length=J.sum) :
    Packs G (unionV (verts P) (verts R')) (I++J) ∧ linked G Q ∧ Q.Nodup ∧
      apart (unionV (verts P) (verts R')) (verts Q) := by
  obtain ⟨hd₁,hd₂,_⟩ := List.nodup_append.mp hd
  have hu := linkSplit (P:=P++Q) hp
  have hv := linkSplit (P:=P) hu.1
  have hh := splitDifferent hd
  obtain ⟨he,hg,_⟩ := List.nodup_append.mp hd₁
  exact ⟨(Packs.segment hv.1 he hl).append (Packs.segment hu.2 hd₂ hr)
    (fun _ hi => hh _ (List.mem_append_left _ hi)),hv.2,hg,fun x hi hm =>
      hi.elim (fun h => splitDifferent hd₁ _ h hm) (hh x (List.mem_append_right _ hm))⟩

theorem addTwoOnRight (hp : pathOn G (allV n) Q) (hx : x∉Q) (hy : y∉Q)
    (he : adj G x y) (hj : adj G x i) (ht : Q.head?=some i ∨ Q.getLast?=some i) :
    Packs G (plusRoot (plusRoot (verts Q) x) y) [Q.length+2] := by
  obtain ⟨U,hu,hq,hh⟩ : ∃ U, pathOn G (allV n) U ∧ Q.Perm U ∧ U.head?=some i := by
    rcases ht with h|h
    · exact ⟨_,hp,.refl _,h⟩
    exact ⟨_,pathReverse hp,(List.reverse_perm _).symm,List.head?_reverse.trans h⟩
  have h₁ := pathPrepend hu hh hj trivial (fun h => hx (hq.mem_iff.mpr h))
  have h₂ := pathPrepend h₁ rfl (adjSym he) trivial (fun h =>
    (List.mem_cons.mp h).elim (adjNe he).symm (fun h' => hy (hq.mem_iff.mpr h')))
  apply Packs.mono (Packs.single (vertexSupport h₂) (k:=Q.length+2) (by simp [hq.length_eq]))
  intro z hz
  rw [permSupport hq]
  simpa [plusRoot,verts] using hz

/-- A block is tested at both exposed endpoints of its shortened segment.
The rest of the path is cut into the original unaffected blocks. -/
def Denied (A : VSet n) (F : List Nat) (P : WalkList n) : Prop :=
  ∀ (I : List Nat) (k : Nat) (J : List Nat), F=I++k::J → ∀ (L Q R : WalkList n), P=L++Q++R →
    L.length=I.sum → Q.length+2=k → ∀ i, Q.head?=some i ∨ Q.getLast?=some i → ¬A i

theorem noAttachment (h : pathOn G (allV n) P) (hl : P.length+2=F.sum)
    (he : adj G x y) (hx : x∉P) (hy : y∉P) (hno : ¬Packs G (allV n) F)
    (hs : ∀ i, A i → adj G x i) : Denied A F P := by
  intro I k J hF L Q R hP hL hQ i hi hA
  subst P F
  simp only [List.length_append,List.sum_append,List.sum_cons] at hl
  obtain ⟨hu,hv,hd,hx'⟩ := pieceAround (J:=J) h.2.2.2 h.2.1 hL (by omega)
  have hn : Q≠[] := by intro hh;subst Q;simp at hi
  have hg : pathOn G (allV n) Q := ⟨hn,hd,fun _ _ => trivial,hv⟩
  simp only [List.mem_append, not_or] at hx hy
  have ht := addTwoOnRight hg hx.1.2 hy.1.2 he (hs i hA) hi
  rw [hQ] at ht
  have hsep : apart (unionV (verts L) (verts R)) (plusRoot (plusRoot (verts Q) x) y) := by
    rintro z hz (rfl|rfl|hz')
    · exact hz.elim hy.1.1 hy.2
    · exact hz.elim hx.1.1 hx.2
    exact hx' _ hz hz'
  apply hno
  have hp : ((I++J)++[k]).Perm (I++k::J) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁:=J) (l₂:=[k])).append_left I
  exact ((hu.append ht hsep).perm hp).mono (fun _ _ => trivial)

theorem TailOpening.both (hp : TailOpening G H C P x y) (hr : rep c H)
    (hx : x∉C) (hy : y∉C) (hL : C.length+2=F.sum) (ha : ¬HasRainbowCopy c F) :
    Denied (into G (verts C) x) F P ∧ Denied (into G (verts C) y) F P := by
  have hx' : x∉P := fun hh => hx (hp.perm.mem_iff.mpr hh)
  have hy' : y∉P := fun hh => hy (hp.perm.mem_iff.mpr hh)
  have hl : P.length+2=F.sum := by rw [←hp.perm.length_eq,hL]
  have hno : ¬Packs H (allV n) F := fun h => ha (h.rainbowCopy hr)
  exact ⟨noAttachment hp.hp hl hp.join hx' hy' hno (fun _ hi => hp.spokes _ hi.2),
    noAttachment hp.hp hl (adjSym hp.join) hy' hx' hno (fun _ hi => hp.other _ hi.2)⟩


theorem TailOpening.scatter (hp : TailOpening G H C P x y)
    (h : Orbit G (allV n) C f) (hz : z∉C) :
    Scattered (into G (verts C) z) P := by
  intro u v hu hv he
  obtain ⟨e,he,hh⟩ := he
  exact h.noEdgeAtRow hz ⟨e,he,hp.arc _ hh⟩ hu.2 hv.2

theorem Scattered.pieces (h : Scattered A (P++Q)) :
    Scattered A P ∧ Scattered A Q := by
  exact ⟨fun i j hi hj ⟨e,he,hm⟩ => h i j hi hj
    ⟨e,he,pathAppend P Q _ (List.mem_append_left _ hm)⟩,
    fun i j hi hj ⟨e,he,hm⟩ => h i j hi hj
    ⟨e,he,pathAppend P Q _ (List.mem_append_right _ hm)⟩⟩

theorem Scattered.first (h : Scattered A (x::y::P)) (hd : (x::y::P).Nodup) :
    ¬(A x ∧ A y) := by
  have hn : x≠y := by have := (List.nodup_cons.mp hd).1;simp at this;exact this.1
  obtain ⟨e,he⟩ := pairExists hn
  have hm : e∈edgeBetween x y := by simp [he]
  exact fun hh => h x y hh.1 hh.2 ⟨e,hm,by simp [pathGraph,pathEdges,onEdges,he]⟩

theorem Scattered.half {P : WalkList n} (h : Scattered A P) (hd : P.Nodup) :
    2*hits A P≤P.length+1 := by
  cases P with
  | nil => simp [hits]
  | cons x P =>
    cases P with
    | nil => by_cases hx : A x <;> simp [hits,hx]
    | cons y P =>
      have hx := h.first hd
      have hs := (h.pieces (P:=[x,y]) (Q:=P)).2
      have hh := hs.half (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
      have ht : hits A [x,y] ≤ 1 := by
        by_cases h' : A x
        · have hy : ¬A y := fun hy => hx ⟨h',hy⟩
          simp [hits,h',hy]
        by_cases hy : A y <;> simp [hits,h',hy]
      rw [show x::y::P = [x,y]++P by rfl,hitsAppend,List.length_append]
      simp;omega
termination_by P.length

end
end MixedForest
