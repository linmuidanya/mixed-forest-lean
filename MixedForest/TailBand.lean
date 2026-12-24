import MixedForest.WindowPart

/-! # Paths in the main exterior and the cost of a heavy pair -/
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

def highRow (G : Graph n) (A : VSet n) (x : Fin n) :=
  card A<4*card (into G A x)

structure TailBand (G : Graph n) (A W : VSet n) (d : Nat) : Prop where
  apart : EvenForest.apart W A
  cost : ∀ X,inside X W → 0<card X → 2*countIn G X+(d+1)≤(d+1)*card X
  pair : ∀ x y,W x → W y → adj G x y →
    3*(card (into G A x)+card (into G A y))≤2*card A
  long : ∀ P : WalkList n, ∀ x y, pathOn G W P → P.head?=some x → P.getLast?=some y →
    3≤P.length → highRow G A x → highRow G A y → False

theorem toRoot {T : VSet n} (hg : connected G T) (hi : inside A T)
    (ha : 0<card A) (hc : component G (diffV T A) X) :
    ∃ x, X x ∧ hasRoot G A x := by
  apply Classical.byContradiction;intro hn
  obtain ⟨x,hx⟩ := hc.2.1.1
  obtain ⟨a,ha⟩ := cardPos ha
  have hh := propagate hg (hc.1 _ hx).1 hx (by
    intro u v hu _ hv he
    by_cases hv' : A v
    · exact (hn ⟨u,hu,v,hv',he⟩).elim
    exact hc.2.2 _ _ hu ⟨hv,hv'⟩ he)
  exact (hc.1 _ (hh a (hi _ ha))).2 ha

theorem ShortWindow.band (h : ShortWindow c F q b η 𝒯 G C)
    (hg : connected G S) (hi : inside (verts C) S)
    (hd : C.length+d+2=F.sum) : TailBand G (verts C) (diffV S (verts C)) d := by
  have ht := h.params
  have hm := h.lower; have hu := h.upper
  have hc := cardList h.best.1.2.1
  obtain ⟨f,hf⟩ := oriented h.best
  refine ⟨fun _ h => h.2,?_,?_,?_⟩
  · intro X hx hpos
    apply egCycleBound (by omega) hpos
    intro Q hQ
    have hqq := (cycleVertexTwoConnected (cycleWiden hQ (fun _ _ => trivial))).2.1
    obtain ⟨y,hy⟩ := hqq.1
    have hl : inside (verts Q) (diffV S (verts C)) := fun _ hv => hx _ (hQ.2.2.1 _ hv)
    obtain ⟨T,hT,hy'⟩ := componentAt G (hl _ hy)
    have hsub : inside (verts Q) T := propagate hqq hy hy' (fun _ _ hu _ hv he =>
      hT.2.2 _ _ hu (hl _ hv) he)
    obtain ⟨x,hx',ha⟩ := toRoot hg hi (by omega) hT
    have hh : cycleOn G T Q := ⟨hQ.1,hQ.2.1,hsub,hQ.2.2.2⟩
    obtain ⟨P,hp,h₀,h₁⟩ := rootedLength hT.2.1 hx' hh
    obtain ⟨Z,hZ,hz⟩ := cycleAppend h.best.1 ha
      (k:=P.length) (y:=P.getLast hp.1)
      ⟨_,pathWiden hp (fun _ hv => (hT.1 _ hv).2),h₀,List.getLast?_eq_some_getLast hp.1,rfl⟩
    have := (noStringOf h.mixed h.avoids).short (by omega) h.repr.2.1 hZ
    omega
  · intro x y hx hy he
    rw [hc]
    exact (hf.tailLengths (by omega) (x:=x) (y:=y)
      (path2 trivial trivial he)
      (by simp [apart,verts];exact ⟨hx.2,hy.2⟩)
      rfl rfl (by simp)).1
  intro P x y hp h₁ h₂ hl hx hy
  have := (hf.tailLengths (by omega)
    (pathWiden hp (fun _ _ => trivial)) (fun _ hv => (hp.2.2.1 _ hv).2)
    h₁ h₂ (by omega)).2 hl
  unfold highRow at hx hy
  omega


theorem pathDistinctLength (hx : P.head?=some x) (hy : P.getLast?=some y)
    (hn : x≠y) : 2≤P.length := by
  rcases P with _|⟨a,_|⟨b,L⟩⟩
  · simp at hx
  · simp at hx hy;exact (hn (hx.symm.trans hy)).elim
  simp

theorem heavyEdge (h : TailBand G A W d) (hi : inside X W) (hc : connected G X)
    (hx : X x) (hy : X y) (hn : x≠y)
    (hx' : highRow G A x) (hy' : highRow G A y) : adj G x y := by
  obtain ⟨P,hp,h₁,h₂⟩ := hc.2 x y hx hy
  have hs : P.length<3 := Nat.lt_of_not_ge (fun hl =>
    h.long P x y (pathWiden hp hi) h₁ h₂ hl hx' hy')
  have := pathDistinctLength h₁ h₂ hn
  rcases P with _|⟨a,_|⟨b,_|⟨z,L⟩⟩⟩ <;> simp at hs this <;> try omega
  simp at h₁ h₂
  subst a;subst b
  exact indexAdj (i:=0) hp.2.2.2 hp.2.1 rfl rfl

theorem heavyOnly (h : TailBand G A W d) (hi : inside X W) (hc : connected G X)
    (hx : X x) (hy : X y) (hn : x≠y) (hx' : highRow G A x) (hy' : highRow G A y)
    (hz : X z) (hz' : highRow G A z) : z=x ∨ z=y := by
  apply Classical.byContradiction;intro hh
  have h₁ := heavyEdge h hi hc hx hy hn hx' hy'
  have h₂ := heavyEdge h hi hc hy hz (fun he => hh (.inr he.symm)) hy' hz'
  exact h.long _ x z
    (path3 (hi _ hx) (hi _ hy) (hi _ hz) h₁ h₂ (fun he => hh (.inl he.symm)))
    rfl rfl (by simp) hx' hz'

theorem bridgePrice (h : TailBand G A W d) (hi : inside X W)
    (hx : X x) (hy : X y) (hn : x≠y) (hx' : highRow G A x) (hy' : highRow G A y) :
    2*countIn G X+2*(d+1) ≤ (d+1)*card X+2 := by
  obtain ⟨T,hT,hxt⟩ := componentAt G (show without X y x from ⟨hx,hn⟩)
  let U := diffV X T
  have ht : inside T X := fun _ h => (hT.1 _ h).1
  have hu : U y := ⟨hy,fun h => (hT.1 _ h).2 rfl⟩
  have ha (z v) (hz : T z) (hv : U v) (he : adj G z v) : z=x ∧ v=y := by
    have hv' : v=y := by
      apply Classical.byContradiction;intro hv'
      exact hv.2 (hT.2.2 _ _ hz ⟨hv.1,hv'⟩ he)
    subst v
    refine ⟨?_,rfl⟩
    apply Classical.byContradiction;intro hn'
    obtain ⟨P,hp,h₁,h₂⟩ := hT.2.1.2 z x hz hxt
    have hlen := pathDistinctLength h₁ h₂ hn'
    have hny : y∉P := fun he => hu.2 (hp.2.2.1 _ he)
    have hq := pathPrepend (pathWiden hp (fun _ h => hi _ (ht _ h))) h₁
      (adjSym he) (hi _ hy) hny
    have hl : (y::P).getLast?=some x := by
      cases P with
      | nil => simp at h₁
      | cons a L => simpa using h₂
    exact h.long _ y x hq rfl hl (by simp;omega) hy' hx'
  have hcost : contacts G T U≤1 := by
    rw [contacts_step G (cutApart _ _) hxt]
    have hzero : noCross G (without T x) U :=
      fun z v hz hv he => hz.2 (ha z v hz.1 hv he).1
    rw [hzero.zero,Nat.zero_add]
    have hs : inside (into G U x) (verts [y]) := by
      intro v hv; simp [verts,(ha x v hxt hv.1 hv.2).2]
    exact Nat.le_trans (cardMono hs) (Nat.le_of_eq (cardList (show [y].Nodup by simp)))
  have h1 := h.cost T (fun _ h => hi _ (ht _ h)) (by
    have := removeOneCard hxt;omega)
  have h2 := h.cost U (fun _ h => hi _ h.1) (by have := removeOneCard hu;omega)
  rw [splitRect G ht,←cardSubtract ht,Nat.mul_add (d+1)]
  unfold U at hcost h2
  omega

end
end MixedForest
