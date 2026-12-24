import MixedForest.Band

/-! # The high-degree set and the distinguished vertices -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


structure UpperChoice (G : Graph n) (N d : Nat) (S T : VSet n) : Prop where
  insideT : inside T S
  many : N-2+card T ≤ card S
  regular : ∀ x, S x → ¬ T x → d ≤ degreeIn G S x
  finalDeg : ∀ x, T x → deg G x = d
  special : ∀ x, T x → d + card T ≤ degreeIn G S x + 5 ∨ d = 5 ∧ card T=1
  twice : d = 5 → card T = 2 → ∃ x, T x ∧ 2 < degreeIn G S x

theorem ordinaryChoice (hn : N-2 ≤ card S) (hd : ∀ x, S x → d ≤ degreeIn G S x) :
    ∃ T, UpperChoice G N d S T := by
  let T := diffV S S
  have ht : ∀ x, ¬T x := fun x h => h.2 h.1
  have hc := cardSubtract (S:=S) (A:=S) (fun _ h => h)
  change card S + card T=card S at hc
  exact ⟨T,fun x h => h.1,by omega,fun x h _ => hd x h,fun x h => (ht x h).elim,
    fun x h => (ht x h).elim,fun _ h => by omega⟩

theorem Level.mono (h : Level c G d) (hk : k ≤ d) : Level c G k :=
  ⟨fun x y z hx hy hz => h.no x y z (Nat.le_trans hx hk) (Nat.le_trans hy hk) (Nat.le_trans hz hk),
   fun a x y hx hy => h.spokes a x y (Nat.le_trans hx hk) (Nat.le_trans hy hk)⟩

theorem allLevelFour (h : Level c G 4) (hb : Balanced c G)
    (hc : atLevel G 4 ≤ 2) (hx : levelSet G 5 x)
    (hl : degreeIn G (upperRows G 4) x ≤ 2) :
    2 ≤ atLevel G 4 ∧ ∀ y, levelSet G 4 y → adj G x y := by
  have he : ¬lowerRows G 4 x := by unfold levelSet at hx;unfold lowerRows;omega
  have hp := upperDegreeSplit G (S:=lowerRows G 4) he
  have ha := hb.atMostOne (a:=x) h.spokes (T:=lowerRows G 3)
    (by intro t ht; exact Nat.le_succ_of_le ht)
    (by intro t ht;unfold levelSet at hx;unfold lowerRows at ht; omega)
  have hi : inside (into G (lowerRows G 3) x) (into G (lowerRows G 4) x) :=
    fun v hv => ⟨Nat.le_succ_of_le hv.1,hv.2⟩
  have hc' := cardSubtract hi
  have ht : inside (diffV (into G (lowerRows G 4) x) (into G (lowerRows G 3) x))
      (levelSet G 4) := by
    intro a hh;unfold levelSet;unfold diffV into lowerRows at hh; grind
  have hd := cardMono ht
  change deg G x=5 at hx
  unfold upperRows at hl
  unfold atLevel at *
  have eq := eqOfCard ht (by omega)
  exact ⟨by omega,fun y hy => by rw [←eq] at hy;exact hy.1.2⟩

theorem doubleLow (h : Level c G 4) (hb : Balanced c G)
    (hc : atLevel G 4 ≤ 2) (hh : atLevel G 5 = 2) :
    ∃ x, levelSet G 5 x ∧ 2 < degreeIn G (upperRows G 4) x := by
  apply Classical.byContradiction; intro hn
  obtain ⟨a,b,ha,hb',hne⟩ := twoVerts (A:=levelSet G 5) (Nat.le_of_eq hh.symm)
  obtain ⟨hl,h₁⟩ := allLevelFour h hb hc ha (Nat.le_of_not_gt fun hh => hn ⟨a,ha,hh⟩)
  have h₂ := (allLevelFour h hb hc hb' (Nat.le_of_not_gt fun hh => hn ⟨b,hb',hh⟩)).2
  obtain ⟨x,y,hx,hy,he⟩ := twoVerts (A:=levelSet G 4) hl
  unfold levelSet at ha hb' hx hy
  exact noDoubleOrigin hb.full.1 h.spokes (a:=a) (b:=b)
    (by unfold lowerRows;omega) (by unfold lowerRows;omega) hne
    (show lowerRows G 4 x from Nat.le_of_eq hx) (Nat.le_of_eq hy) he
    (h₁ _ hx) (h₁ _ hy) (h₂ _ hx) (h₂ _ hy)

theorem lowerBandHigh (hb : Balanced c G) (hd : 5 ≤ d)
    (hh : Level c G d) (hc : N-2 ≤ card (upperRows G d))
    (he : atLevel G d + atLevel G (d-1) ≤ 4 ∨ d=5 ∧ atLevel G d=1) :
    UpperChoice G N d (upperRows G (d-1)) (levelSet G d) := by
  have he' := hh.mono (show d-1≤d by omega)
  have hi : inside (levelSet G d) (upperRows G (d-1)) := by
    unfold inside upperRows outside lowerRows levelSet;intro x;omega
  refine ⟨hi,?_,?_,fun _ hx => hx,?_,?_⟩
  · have ht := partCardSplit (S:=upperRows G d) (V:=levelSet G d) (U:=upperRows G (d-1))
      (by intro x hx hy;unfold upperRows outside lowerRows levelSet at *;omega)
      (by intro x;unfold upperRows outside lowerRows levelSet; omega)
    omega
  · intro x hx hy
    have ht := hb.atMostOne (a:=x) hh.spokes (T:=lowerRows G (d-1))
      (fun v h => Nat.le_trans h (Nat.sub_le _ _))
      (by intro v hv; unfold upperRows outside lowerRows levelSet at *;omega)
    have := upperDegreeSplit G (S:=lowerRows G (d-1)) (a:=x) hx
    unfold upperRows outside lowerRows levelSet at *
    omega
  · intro x hx
    have ht := hb.levelInternal he' (hi _ hx)
    unfold atLevel at *;omega
  · rintro rfl hx
    apply doubleLow he' hb _ hx
    change card (levelSet G 4) ≤ 2
    change atLevel G 5 + atLevel G 4 ≤ 4 ∨ 5=5 ∧ atLevel G 5=1 at he
    unfold atLevel at *;omega

theorem chooseUpper (w : RestoreWindow N d q n D)
    (h : Trial c J N D) (hb : Balanced c G) (hr : RestoreData N d q b η)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c) (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N) :
    ∃ S T, UpperChoice G N d S T := by
  have hd := hr.range.1
  have hp : ∀ {i}, Level c G i → N-2 ≤ card (upperRows G i) := fun {_} => h.highSize hb.full (by have := hr.range.2.1;omega) hk hn
  rcases levelChoice w h hb hr with ⟨i,hi,h',he⟩|⟨hl,_,he⟩
  · exact ⟨_,ordinaryChoice (hp h') fun x hx => by have := hb.levelInternal h' hx;omega⟩
  exact ⟨_,_,lowerBandHigh hb hd hl (hp hl) he⟩


theorem equalSingle (hx : T x) (hy : T y) (hc : card T ≤ 1) : x = y := by
  apply Classical.byContradiction; intro hn
  have := removeOneCard hx
  have := removeOneCard (show without T x y from ⟨hy,Ne.symm hn⟩)
  omega

structure High (G : Graph n) (N d : Nat) (S T : VSet n) : Prop
    extends UpperChoice G N d S T where
  except : ∀ x, T x → d + card T ≤ degreeIn G S x + 5

theorem UpperChoice.keep (h : UpperChoice G N d S T) :
    ∃ S' T', High G N d S' T' := by
  by_cases hh : ∀ x, T x → d+card T ≤ degreeIn G S x+5
  · exact ⟨_,_,h,hh⟩
  obtain ⟨x,hx⟩ : ∃ x, T x ∧ d+card T > degreeIn G S x+5 := by
    apply Classical.byContradiction
    exact fun hn => hh fun x hx => Nat.le_of_not_gt fun he => hn ⟨x,hx,he⟩
  have ⟨ht,he⟩ := hx
  have ⟨hd,hc⟩ := (h.special x ht).resolve_left (Nat.not_le_of_gt he)
  have hp : card (into G S x) = 0 := by rw [intoEq G (h.insideT _ ht)];omega
  have hn : ∀ v, diffV S T v → d ≤ degreeIn G (diffV S T) v := by
    intro v hv
    have hm := h.regular v hv.1 hv.2
    have hs := degreeDiff G h.insideT hv.1 hv.2
    by_cases hpos : 0 < card (into G T v)
    · obtain ⟨z,hz⟩ := cardPos hpos
      have hh := equalSingle ht hz.1 (Nat.le_of_eq hc)
      subst z
      have := removeOneCard (show into G S x v from ⟨hv.1,adjSym hz.2⟩)
      omega
    omega
  have hcard := cardSubtract h.insideT
  have hu := h.many
  let S' := diffV S T
  let T' := diffV S' S'
  have h0 : ∀ v, ¬T' v := fun v h => h.2 h.1
  have h' : UpperChoice G N d S' T' := by
    have hh := cardSubtract (S:=S') (A:=S') (fun _ h => h)
    change card S'+card T'=card S' at hh
    change card T+card S'=card S at hcard
    exact ⟨fun _ h => h.1,by omega,fun v hv _ => hn _ hv,fun v hv => (h0 v hv).elim,
      fun v hv => (h0 v hv).elim,fun _ h => by omega⟩
  refine ⟨_,_,h',?_⟩
  exact fun v hv => (h0 v hv).elim

end
end MixedForest
