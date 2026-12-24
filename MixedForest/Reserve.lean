import MixedForest.Early
import EvenForest.CycleNormal
import EvenForest.CycleDense

/-!
# Reserving an actual edge
The optimization ranges over representatives as well as over edges. The loss estimate
allows the exchange of a representative even when the proposed edge was absent.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}


theorem indAdj : adj (induced G S) x y ↔ adj G x y ∧ S x ∧ S y := by
  constructor
  · rintro ⟨e,he,hg,hs⟩
    refine ⟨⟨e,he,hg⟩,?_⟩
    unfold endsIn at hs
    rcases pairVertices he with h | h <;> grind
  · rintro ⟨⟨e,he,hg⟩,hx,hy⟩
    refine ⟨e,he,hg,?_⟩
    unfold endsIn
    rcases pairVertices he with h | h <;> grind

/-- The exact version of the vertex deletion count in EvenForest.Bounds. -/
theorem eraseCount (G : Graph n) (S : VSet n) (x : Fin n) :
    countIn G S = countIn G (without S x) + degreeIn G S x := by
  unfold countIn degreeIn
  rw [← CycleBound.incidentSize]
  apply splitSize
  · intro e
    unfold induced endsIn without incident
    grind
  intro e h h'
  have hh := h'.2
  unfold induced endsIn without at h
  unfold incident at hh
  grind

theorem eraseDegree (G : Graph n) (hx : S x) (hy : S y) (hne : y ≠ x) :
    degreeIn G S y = degreeIn G (without S x) y + (if adj G x y then 1 else 0) := by
  have he : neighbors (induced G (without S x)) y =
      without (neighbors (induced G S) y) x := by
    funext z
    apply propext
    simp only [neighbors,indAdj,without,hy,true_and]
    grind
  have ha : neighbors (induced G S) y x ↔ adj G x y :=
    ⟨fun h => adjSym (indAdj.mp h).1, fun h => indAdj.mpr ⟨adjSym h,hy,hx⟩⟩
  unfold degreeIn deg
  rw [he]
  split
  · next h => exact (removeOneCard (ha.mpr h)).symm
  · next h =>
    have hw : without (neighbors (induced G S) y) x = neighbors (induced G S) y := by
      funext z
      apply propext
      exact ⟨fun hh => hh.1,fun hh => ⟨hh, by rintro rfl; exact h (ha.mp hh)⟩⟩
    rw [hw,Nat.add_zero]

/-- The rows free after use of the edge uv. -/
def free (u v : Fin n) : VSet n := fun x => x ≠ u ∧ x ≠ v

theorem free_symm (u v : Fin n) : free u v = free v u := by
  funext z
  exact propext and_comm

theorem free_eq (u v : Fin n) : without (without (allV n) v) u = free u v := by
  funext z
  apply propext
  simp [without,allV,free,and_comm]

theorem free_card (h : u ≠ v) : card (free u v) + 2 = n := by
  have h1 := removeOneCard (X := allV n) (x:=v) trivial
  have h2 := removeOneCard (X := without (allV n) v) (x:=u) ⟨trivial,h⟩
  rw [free_eq] at h2
  have h3 : card (allV n) = n := cardAll n
  omega

structure Reserved (c : Coloring n) (R : Graph n) (u v : Fin n)
    (A : VSet n := allV n) : Prop where
  full : rep c R
  pair : adj R u v
  left : A u
  right : A v
  best : ∀ H a b, rep c H → adj H a b → A a → A b →
    countIn H (free a b) ≤ countIn R (free u v)

variable {A : VSet n}

theorem getReserved (c : Coloring n) (hs : ∃ u v, A u ∧ A v ∧ u ≠ v) :
    ∃ R u v, Reserved c R u v A := by
  let P (i : Nat) := ∃ R u v, rep c R ∧ adj R u v ∧ A u ∧ A v ∧ countIn R (free u v) = i
  have hP : ∃ i, P i := by
    obtain ⟨u,v,hu,hv,hne⟩ := hs
    obtain ⟨R,hr⟩ := getRep c
    obtain ⟨e,he⟩ := pairExists hne
    exact ⟨_,swapIn c R e,u,v,exchange hr e,⟨e,by simp [he],.inl rfl⟩,hu,hv,rfl⟩
  have hb : ∀ i, P i → i ≤ size (complete n) := by
    rintro _ ⟨G,x,y,_,_,_,_,rfl⟩
    exact CycleBound.monoSize (G := induced G (free x y)) fun _ _ => trivial
  obtain ⟨_,⟨R,u,v,hr,hp,hu,hv,rfl⟩,hmax⟩ := attain P _ hP hb
  exact ⟨R,u,v,hr,hp,hu,hv,fun H a b hh ha hx hy =>
    hmax _ ⟨H,a,b,hh,ha,hx,hy,rfl⟩⟩

theorem getReserve (c : Coloring n) (hn : 2 ≤ n) :
    ∃ R u v, Reserved c R u v (allV n) :=
  getReserved c ⟨⟨0,by omega⟩,⟨1,by omega⟩,trivial,trivial,by simp⟩

theorem Reserved.symm (h : Reserved c R u v A) : Reserved c R v u A := by
  refine ⟨h.full,adjSym h.pair,h.right,h.left,?_⟩
  rw [free_symm v u]
  exact h.best

theorem Reserved.compete (h : Reserved c R u v A) (hx : A x) (hne : x ≠ v) :
    countIn R (free x v) ≤ countIn R (free u v) + (if adj R x v then 0 else 1) := by
  split
  · next ha => exact h.best _ _ _ h.full ha hx h.right
  · obtain ⟨e,he⟩ := pairExists hne
    have ha : adj (swapIn c R e) x v := ⟨e,by simp [he],.inl rfl⟩
    have hm := h.best _ _ _ (exchange h.full e) ha hx h.right
    exact Nat.le_trans (CycleBound.swapSize h.full.1 (endsIn (free x v)) e)
      (Nat.add_le_add_right hm 1)

theorem Reserved.oneEnd (h : Reserved c R u v A) (hx : A x) (hfree : free u v x) :
    degreeIn R (without (allV n) v) u + (if adj R v x then 1 else 0) ≤
      degreeIn R (free u v) x + (if adj R u x then 1 else 0) + 1 := by
  have ha := h.compete hx hfree.2
  have hb := eraseCount R (without (allV n) v) u
  have hc := eraseCount R (without (allV n) v) x
  have hd := eraseDegree R (S := without (allV n) v) ⟨trivial,adjNe h.pair⟩
    ⟨trivial,hfree.2⟩ hfree.1
  rw [free_eq] at hb hc hd
  have hs : adj R x v ↔ adj R v x := ⟨adjSym,adjSym⟩
  simp only [hs] at ha
  split at ha <;> rename_i hv <;> simp only [hv,ite_true,ite_false] <;> omega

theorem Reserved.price (h : Reserved c R u v A) (hx : A x) (hfree : free u v x) :
    UsesColors c ≤ countIn R (free u v) + 2 * degreeIn R (free u v) x + 3 := by
  have h1 := h.oneEnd hx hfree
  have h2 := h.symm.oneEnd hx (x:=x) ⟨hfree.2,hfree.1⟩
  rw [free_symm v u] at h2
  have h3 := eraseCount R (allV n) v
  have h4 := eraseCount R (without (allV n) v) u
  have h5 := eraseDegree R (S:=allV n) (x:=u) (y:=v) trivial trivial (adjNe h.pair).symm
  simp only [h.pair,ite_true] at h5
  rw [free_eq] at h4
  have h6 : countIn R (allV n) = UsesColors c := by
    unfold countIn
    rw [inducedUniverse,repSize h.full]
  omega


theorem pathOfAdj (ha : adj G u v) : pathOn G (allV n) [u,v] := by
  refine ⟨by simp,by simp [adjNe ha],fun _ _ => trivial,?_⟩
  simpa [pathGraph,pathEdges] using edgeOfAdj ha

/-- A path of prescribed order and a complementary path can be cut
at any of the component boundaries of the target. -/
theorem splitPack (hr : rep c R) {P Q : WalkList n}
    (hp : pathOn R S P) (hq : pathOn R T Q)
    (hd : ∀ x ∈ P, x ∉ Q) (hm : m ∈ F)
    (hl : P.length = m) (ht : Q.length + m = F.sum) :
    HasRainbowCopy c F := by
  have hperm := List.perm_cons_erase hm
  have hs := perm_total hperm
  rw [List.sum_cons] at hs
  apply rainbowContain (cutPair (U:=[m]) (V:=F.erase m) hperm)
  apply repCopy hr
  refine ⟨[P,Q],⟨by simp [hl]; omega,?_⟩,?_⟩
  · simp [List.nodup_append,hp.2.1,hq.2.1]
    rintro x hx _ hy rfl
    exact hd x hx hy
  intro e he
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
  exact he.elim (hp.2.2.2 e) (hq.2.2.2 e)

theorem pathAndPair (hr : rep c R) (ha : adj R u v) (h2 : 2 ∈ F)
    (hp : hasPath R (free u v) m) (hs : m + 2 = F.sum) :
    HasRainbowCopy c F := by
  obtain ⟨Q,hq,hl⟩ := hp
  apply splitPack hr (pathOfAdj ha) hq _ h2 rfl (hl ▸ hs)
  intro x hx hq'
  have := hq.2.2.1 x hq'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  exact hx.elim this.1 this.2

end
end MixedForest
