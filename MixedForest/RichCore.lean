import MixedForest.RestoreTriple

/-! # The dense core obstruction for a triple and a pair -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


variable {z : Fin n}

theorem hostedLoss {i j : Nat} (hr : rainbow c G)
    (hi : i ∉ colors c (induced (complete n) S) ∨ j ∉ colors c (induced (complete n) S)) :
    countIn G S ≤ countIn (EvenForest.discard c G [i,j]) S + 1 := by
  have ha {a : Nat} (hh : a ∉ colors c (induced (complete n) S))
      (e : Edge n) (he : endsIn S e) : c e ≠ a :=
    fun h => hh ((memColors a).mpr ⟨e,⟨trivial,he⟩,h⟩)
  rcases hi with h|h
  · apply Nat.le_trans (discardLoss hr S [j])
    apply Nat.add_le_add_right
    exact monoSize (fun e he =>
      ⟨⟨he.1.1,fun ht => (List.mem_cons.mp ht).elim (ha h e he.2) he.1.2⟩,he.2⟩)
  apply Nat.le_trans (discardLoss hr S [i])
  apply Nat.add_le_add_right
  exact monoSize (fun e he =>
    ⟨⟨he.1.1,by have := ha h e he.2;have := he.1.2;simp_all⟩,he.2⟩)

theorem richTriple (hr : rep c G) (h3 : 3 ∈ F)
    (hs : card S + 3 = F.sum) (h0 : 3 ≤ card S)
    (hk : chooseTwo (card S)+4 ≤ countIn G S + card S)
    (hx : ¬ S x) (hy : ¬ S y) (hz : ¬ S z) (hne : [x,y,z].Nodup)
    (hd : col c x y ≠ col c y z) :
    HasRainbowCopy c F := by
  simp at hne
  obtain ⟨R,hR,h1,h2,h3'⟩ := prescribedPair hr hne.1.1 hne.2 hd
  obtain ⟨P,hP,hl⟩ := denseTrace (S:=S) (by omega) (G:=R) (by have := h3' S; omega)
  have ht := pathPrepend (pathOfAdj h2) rfl h1 trivial (by simp [hne])
  apply splitPack hR ht hP _ h3 rfl (by omega)
  intro a ha he
  have := hP.2.2.1 _ he
  simp at ha;grind

theorem richFinish (hr : rep c G) (h2 : 2 ∈ F) (h3 : 3 ∈ F)
    (hs : card S + 3 = F.sum) (hs' : F.sum ≤ n) (h0 : 3 ≤ card S)
    (hk : chooseTwo (card S)+4 ≤ countIn G S + card S)
    (hK : chooseTwo (card S)+2 ≤ UsesColors c) :
    HasRainbowCopy c F := by
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,habs⟩ :=
    incidentChoice (S:=S) (c:=c) (by omega) (by omega) hK
  have hxy := adjNe (show adj (complete n) x y from ⟨e,he,trivial⟩)
  rw [eqCol c he,eqCol c hf] at hne habs
  obtain ⟨u,hu⟩ := cardPos (S:=without (without (outside S) x) y) (by
    have := cardOutside S
    have := removeOneCard (X:=outside S) (x:=x) hx
    have := removeOneCard (X:=without (outside S) x) (x:=y) ⟨hy,hxy.symm⟩
    omega)
  have hux := hu.1.2
  have huy := hu.2
  have hu' : ¬S u := hu.1.1
  by_cases hc : col c u x = col c x y
  · have hyz : y ≠ z := by grind
    obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(u,x),(y,z)])
      (by simp [hux,hyz]) (by simp [shade,hc,hne])
    have hb := hostedLoss hr.1 habs
    have hl := monoCount hsub S
    simp only [List.map_cons,List.map_nil,shade,hc] at hl
    obtain ⟨P,hp,hz',hp'⟩ := denseStart (G:=R) hz h0 (by omega)
    have ht := pathPrepend (pathWiden hp (T:=allV n) (fun _ _ => trivial)) hz'
      (ha (y,z) (by simp)) trivial (fun h => hy (hp.2.2.1 _ h))
    apply splitPack hR (pathOfAdj (ha (u,x) (by simp))) ht _ h2 rfl (by simp;omega)
    intro a h₁ h₂
    simp at h₁ h₂
    have : x ∉ P := fun h => hx (hp.2.2.1 _ h)
    have : u ∉ P := fun h => hu' (hp.2.2.1 _ h)
    grind
  exact richTriple hr h3 hs h0 hk hu' hx hy (by simp [hux,huy,hxy]) hc


theorem coreIndexMargin (hm : 9 ≤ m) (hi : 2 ≤ k) (h : 2*k ≤ m) :
    chooseTwo (m-k)+k*(k-1)+2*m < chooseTwo m + 6 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  have h1 := twiceChoose m
  have h2 := twiceChoose (m-k)
  rw [show m-k=r+k by omega] at h2 ⊢
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  have h3 := Nat.mul_le_mul_left i (show 5 ≤ 2+i+2*r by omega)
  rw [show 2+i-1=i+1 by omega]
  subst m;grind

/-- This density test is independent of the number of odd components.
It will be applied to one fewer vertex than the support of a fold. -/
theorem corePrice (hr : rep c G) (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hn : F.sum ≤ n)
    (hs : card S + 2 = F.sum) (h0 : 9 ≤ card S)
    (hK : chooseTwo (card S-1)+2 ≤ UsesColors c) (ha : ¬HasRainbowCopy c F) :
    countIn G S + 2 * card S ≤ chooseTwo (card S)+6 := by
  obtain ⟨a,b,hx,hy,hne⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,hp,hsub⟩ := prescribe hr (L:=[(a,b)]) (by simp [hne]) (by simp)
  have hne' : ¬hasPath R S (card S) := by
    rintro ⟨P,hP,hl⟩
    apply ha
    apply splitPack hR (pathOfAdj (hp (a,b) (by simp))) hP _ h2 rfl (by omega)
    intro v hv h'
    have ha' : ¬S a := hx
    have hb' : ¬S b := hy
    have := hP.2.2.1 _ h'
    simp at hv;grind
  have hprice := Nat.le_trans (discardLoss hr.1 S ([(a,b)].map (shade c)))
    (Nat.add_le_add_right (monoCount hsub S) _)
  change countIn G S ≤ countIn R S+1 at hprice
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨i,x,hx,hi,ht,hd,hl⟩ := pathIndex (by omega) hne'
  by_cases hi' : 2 ≤ i
  · have := coreIndexMargin h0 hi' ht
    omega
  rw [eraseCount R S x] at hprice
  have hx' := removeOneCard hx
  have hq := nextChoose (card (without S x))
  rw [hx'] at hq
  have hK' : chooseTwo (card (without S x))+2 ≤ UsesColors c := by
    rwa [show card (without S x)=card S-1 by omega]
  exact ha (richFinish hR h2 h3 (by omega) hn (by omega) (by omega) hK')

end
end MixedForest
