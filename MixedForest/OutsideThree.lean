import MixedForest.Prescribe

/-!
# The three vertices off a dense core
This is the converse to the spanning two-color construction of Fujita,
Kaneko, Schiermeyer and Suzuki.  All host edges used below are prescribed
simultaneously in a full representative.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {z : Fin n}

theorem edgeCol (c : Coloring n) (e : Edge n) : c e = col c e.val.1 e.val.2 := by
  simp [col,edgeBetween,e.property]

structure OutsideThree (S : VSet n) (x y z : Fin n) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  cover : ∀ v, ¬ S v ↔ v = x ∨ v = y ∨ v = z

theorem OutsideThree.out (h : OutsideThree S x y z) :
    ¬ S x ∧ ¬ S y ∧ ¬ S z :=
  ⟨(h.cover _).mpr (.inl rfl),(h.cover _).mpr (.inr (.inl rfl)),
    (h.cover _).mpr (.inr (.inr rfl))⟩

theorem OutsideThree.rotate (h : OutsideThree S x y z) :
    OutsideThree S y z x :=
  ⟨h.yz,h.zx,h.xy,fun v => by rw [h.cover]; grind⟩

/-- No pair-spoke extension forces the opposite-edge rule everywhere. -/
def Opposite (c : Coloring n) (S : VSet n) (x y z : Fin n) :=
  ∀ a, S a → col c x a = col c y z ∧ col c y a = col c z x ∧ col c z a = col c x y

theorem forceOpposite (hr : rep c G) (h2 : 2 ∈ F)
    (hl : 3 ≤ card S) (hs : card S + 3 = F.sum)
    (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (ho : OutsideThree S x y z) (hn : ¬HasRainbowCopy c F) :
    Opposite c S x y z := by
  intro a ha
  obtain ⟨hx,hy,hz⟩ := ho.out
  exact ⟨(Classical.byContradiction fun h =>
    hn (pairSpoke hr h2 hl hs hd hy hz hx ha ho.yz ⟨ho.xy,ho.zx.symm⟩ h)).symm,
    (Classical.byContradiction fun h =>
    hn (pairSpoke hr h2 hl hs hd hz hx hy ha ho.zx ⟨ho.yz,ho.xy.symm⟩ h)).symm,
    (Classical.byContradiction fun h =>
    hn (pairSpoke hr h2 hl hs hd hx hy hz ha ho.xy ⟨ho.zx,ho.yz.symm⟩ h)).symm⟩

theorem Opposite.charge (hop : Opposite c S x y z) (ho : OutsideThree S x y z)
    (hr : rep c G) {L : List Nat} (h1 : col c x y ∈ L) (h2 : col c y z ∈ L)
    (h3 : col c z x ∈ L) :
    UsesColors c ≤ countIn (EvenForest.discard c G L) S + L.length := by
  have aux (a b : Fin n) (ha : ¬ S a) (hne : a ≠ b) : col c a b ∈ L := by
    by_cases hb : S b
    · have := hop b hb
      rcases (ho.cover _).mp ha with rfl|rfl|rfl <;> grind
    have hxy := colSym c x y
    have hyz := colSym c y z
    have hzx := colSym c z x
    rcases (ho.cover _).mp ha with rfl|rfl|rfl <;>
      rcases (ho.cover _).mp hb with h|h|h <;> grind
  apply offCore hr
  intro e he
  have hne : e.val.1 ≠ e.val.2 := by have := e.property; omega
  rw [edgeCol c e]
  by_cases h : S e.val.1
  · rw [colSym]
    exact aux _ _ (fun ht => he ⟨h,ht⟩) hne.symm
  exact aux _ _ h hne

theorem tripleSplice (hr : rep c G) (h3 : 3 ∈ F)
    (hl : 3 ≤ card S) (hs : card S + 3 = F.sum)
    (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (ho : OutsideThree S x y z) (hne : col c x y ≠ col c y z) :
    HasRainbowCopy c F := by
  obtain ⟨R,hR,ha,hb,hc⟩ := prescribedPair hr ho.xy ho.yz hne
  obtain ⟨a,haa⟩ := cardPos (S:=S) (by omega)
  obtain ⟨P,hp,_,hL⟩ := denseStart (G:=R) haa hl (by have := hc S;omega)
  have ht := pathPrepend (pathOfAdj hb) rfl ha trivial
    (by simp [ho.xy,ho.zx.symm])
  apply splitPack hR ht hp _ h3 rfl (by omega)
  intro u hu hv
  exact (ho.cover _).mpr (by simpa using hu) (hp.2.2.1 _ hv)

/-- Spend one spoke on the P₂ and the other two at opposite ends of
a path through the rest of the core. -/
theorem threeSpokes (hr : rep c G) (h2 : 2 ∈ F) (hl : 4 ≤ card S)
    (hs : card S + 3 = F.sum) (ho : OutsideThree S x y z)
    (hop : Opposite c S x y z)
    (hK : chooseTwo (card S) + 3 ≤ UsesColors c) :
    HasRainbowCopy c F := by
  let α := col c y z
  let β := col c z x
  let γ := col c x y
  have small (L : List Nat) (h1 : α ∈ L) (h2 : β ∈ L) (h3 : γ ∈ L) :
      3 ≤ L.length := by
    have := Nat.le_trans (hop.charge ho hr h3 h1 h2)
      (Nat.add_le_add_right (countCap _ _) _)
    omega
  have hab : α ≠ β := fun h => by
    have := small [β,γ] (by simp [h]) (by simp) (by simp)
    simp at this
  have hac : α ≠ γ := fun h => by
    have := small [β,γ] (by simp [h]) (by simp) (by simp)
    simp at this
  have hbc : β ≠ γ := fun h => by
    have := small [α,γ] (by simp) (by simp [h]) (by simp)
    simp at this
  let D := EvenForest.discard c G [α,β,γ]
  have hD : chooseTwo (card S) ≤ countIn D S := by
    have hc : UsesColors c ≤ countIn D S + 3 :=
      hop.charge ho hr (L:=[α,β,γ]) (by simp [γ]) (by simp [α]) (by simp [β])
    omega
  obtain ⟨a,ha⟩ := cardPos (S:=S) (by omega)
  have hc := removeOneCard ha
  have hE := eraseCount D S a
  have hF := degree_lt_card D ha
  have hG := nextChoose (card (without S a))
  rw [hc] at hG
  obtain ⟨P,hp,hP⟩ := denseHamilton (G:=D) (S:=without S a) (by omega)
    (by unfold missing;omega)
  have hq := (dcOpen hp).1
  let i := P.head hq.1
  let j := P.getLast hq.1
  have hi : P.head? = some i := List.head?_eq_some_head hq.1
  have hj : P.getLast? = some j := List.getLast?_eq_some_getLast hq.1
  have hsi := hp.2.2.1 i (List.mem_of_head? hi)
  have hsj := hp.2.2.1 j (List.mem_of_getLast? hj)
  have hx : col c x a = α := (hop _ ha).1
  have hy : col c y i = β := (hop _ hsi.1).2.1
  have hz : col c z j = γ := (hop _ hsj.1).2.2
  obtain ⟨hx',hy',hz'⟩ := ho.out
  have he : x ≠ a ∧ y ≠ i ∧ z ≠ j := by
    exact ⟨fun h => hx' (h.symm ▸ ha),fun h => hy' (h.symm ▸ hsi.1),
      fun h => hz' (h.symm ▸ hsj.1)⟩
  let L := [(x,a),(y,i),(z,j)]
  have hmap : L.map (shade c) = [α,β,γ] := by simp [L,shade,hx,hy,hz]
  obtain ⟨R,hR,hL,hsub⟩ := prescribe hr (L:=L) (by simp [L,he])
    (by rw [hmap]; simp [hab,hac,hbc])
  rw [hmap] at hsub
  have ha' : adj R x a := hL (x,a) (by simp [L])
  have hi' : adj R y i := hL (y,i) (by simp [L])
  have hj' : adj R z j := hL (z,j) (by simp [L])
  have hI : inside (without S a) (free x a) :=
    fun w hw => ⟨fun h => hx' (h ▸ hw.1),hw.2⟩
  have hQ := pathWiden (pathLift hq hsub) hI
  have hT := pathSnoc hQ hj (adjSym hj')
    ⟨ho.zx,fun h => hz' (h.symm ▸ ha)⟩ (fun h => hz' (hp.2.2.1 _ h).1)
  have hstart : (P ++ [z]).head? = some i := by simp [List.head?_append,hi]
  have hW := pathPrepend hT hstart hi'
    ⟨ho.xy.symm,fun h => hy' (h.symm ▸ ha)⟩
    (by simp [show y ∉ P from fun h => hy' (hp.2.2.1 _ h).1,ho.yz])
  exact pathAndPair hR ha' h2 ⟨_,hW,rfl⟩ (by simp;omega)

def spanExtra (F : List Nat) := if 3 ∈ F then 0 else 1

/-- The number of colors needed above a clique on N−3 vertices. -/
theorem threeOutsideFinish (hr : rep c G) (h2 : 2 ∈ F) (hl : 4 ≤ card S)
    (hs : card S + 3 = F.sum) (ho : OutsideThree S x y z)
    (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (hK : chooseTwo (card S) + 2 + spanExtra F ≤ UsesColors c) :
    HasRainbowCopy c F := by
  apply Classical.byContradiction
  intro hn
  have hop := forceOpposite hr h2 (by omega) hs hd ho hn
  by_cases h3 : 3 ∈ F
  · have h1 : col c x y = col c y z :=
      Classical.byContradiction fun h => hn (tripleSplice hr h3 (by omega) hs hd ho h)
    have h2' : col c y z = col c z x :=
      Classical.byContradiction fun h => hn (tripleSplice hr h3 (by omega) hs hd ho.rotate h)
    have hc := hop.charge ho hr (L:=[col c y z]) (by simp [h1]) (by simp) (by simp [h2'])
    have ht := Nat.le_trans hc (Nat.add_le_add_right (countCap _ _) _)
    simp only [List.length_cons,List.length_nil] at ht
    omega
  simp only [spanExtra,h3,ite_false] at hK
  exact hn (threeSpokes hr h2 hl hs ho hop (by omega))

end
end MixedForest
