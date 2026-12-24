import MixedForest.Closure
import EvenForest.CycleSplit

/-! # Prescribing genuine host edges and charging their colors -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound

def shade (c : Coloring n) (p : Fin n × Fin n) : Nat := col c p.1 p.2

/-- Prescribe any list of pairwise differently colored host edges. Every old
representative of a color outside the list remains available. -/
theorem prescribe (hr : rep c G) {L : List (Fin n × Fin n)}
    (he : ∀ p ∈ L, p.1 ≠ p.2) (hd : (L.map (shade c)).Nodup) :
    ∃ R, rep c R ∧ (∀ p ∈ L, adj R p.1 p.2) ∧
      subgraph (EvenForest.discard c G (L.map (shade c))) R := by
  induction L with
  | nil => exact ⟨G,hr,by simp, fun _ h => h.1⟩
  | cons p L ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    obtain ⟨H,hr',h1,h2⟩ := ih (fun a ha => he a (by simp [ha])) hd.2
    obtain ⟨e,he'⟩ := getEdge (he p (by simp))
    have heq : c e = shade c p := eqCol c he'
    refine ⟨swapIn c H e,exchange hr' e,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact ⟨e,he',.inl rfl⟩
      obtain ⟨f,hf,hg⟩ := h1 q h
      exact ⟨f,hf,.inr ⟨hg,fun hc => hd.1
        (List.mem_map.mpr ⟨q,h,(eqCol c hf).symm.trans (hc.trans heq)⟩)⟩⟩
    · rintro f ⟨hf,hc⟩
      rw [List.map_cons,List.mem_cons] at hc
      exact .inr ⟨h2 f ⟨hf,fun h => hc (.inr h)⟩,fun h => hc (.inl (h.trans heq))⟩

theorem prescribedPair (hr : rep c G) (huv : u ≠ v) (hxy : x ≠ y)
    (hd : col c u v ≠ col c x y) :
    ∃ R, rep c R ∧ adj R u v ∧ adj R x y ∧
      ∀ T, countIn G T ≤ countIn R T + 2 := by
  obtain ⟨R,hR,hp,hs⟩ := prescribe hr (L:=[(u,v),(x,y)])
    (by simp [huv,hxy]) (by simp [shade,hd])
  refine ⟨R,hR,hp (u,v) (by simp),hp (x,y) (by simp),?_⟩
  intro T
  refine Nat.le_trans (discardLoss hr.1 T ([(u,v),(x,y)].map (shade c))) ?_
  exact Nat.add_le_add_right (CycleBound.monoSize fun e he => ⟨hs e he.1,he.2⟩) 2

theorem pathLift {P : WalkList n} (hp : pathOn G S P)
    (hs : subgraph G H) : pathOn H S P :=
  ⟨hp.1,hp.2.1,hp.2.2.1,fun e he => hs e (hp.2.2.2 e he)⟩

theorem denseStart (hx : S x) (hl : 3 ≤ card S)
    (hd : chooseTwo (card S) + 3 ≤ countIn G S + card S) :
    ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.length = card S :=
  pathOrder (denseHamilton hl (by unfold missing;omega)) hx (by omega) (Nat.le_refl _)

/-- A true exterior pair and a spoke at a third vertex realize the required
edge and all remaining paths. Their colors may both occur on the core. -/
theorem pairSpoke {z : Fin n} (hr : rep c G) (h2 : 2 ∈ F)
    (hl : 3 ≤ card S) (hs : card S + 3 = F.sum)
    (hd : chooseTwo (card S) + 5 ≤ countIn G S + card S)
    (hu : ¬S u) (hv : ¬S v) (hx : ¬S x) (hz : S z) (hne : u ≠ v)
    (hfree : free u v x) (hc : col c u v ≠ col c x z) :
    HasRainbowCopy c F := by
  obtain ⟨R,hR,ha,hb,he⟩ := prescribedPair hr hne (show x ≠ z by grind) hc
  obtain ⟨P,hp,hh,ht⟩ := denseStart (G:=R) hz hl (by have := he S; omega)
  have hi : inside S (free u v) := by intro a ht; unfold free;grind
  have hp' := pathPrepend (pathWiden hp hi) hh hb hfree (fun h => hx (hp.2.2.1 _ h))
  exact pathAndPair hR ha h2 ⟨_,hp',rfl⟩ (by rw [List.length_cons];omega)

/-- If all off-core colors lie in L they can be charged only once, even if
representatives of some of them were chosen in the core. -/
theorem offCore (hr : rep c G) (L : List Nat)
    (hc : ∀ e, ¬endsIn S e → c e ∈ L) :
    UsesColors c ≤ countIn (EvenForest.discard c G L) S + L.length := by
  have ht := discardLoss hr.1 (allV n) L
  have h : induced (EvenForest.discard c G L) S = EvenForest.discard c G L := by
    funext e
    apply propext
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    exact Classical.byContradiction fun h' => h.2 (hc e h')
  unfold countIn at *
  rw [inducedUniverse,repSize hr,inducedUniverse] at ht
  rwa [h]

end
end MixedForest
