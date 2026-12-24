import MixedForest.WideCore

/-! # Maximizing the component while keeping the original core colors -/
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


variable {e g₀ : Edge n}

theorem Reserved.freeSet (h : Reserved c R u v (outside U)) : inside U (free u v) :=
  fun _ hi => ⟨fun h' => h.left (h' ▸ hi),fun h' => h.right (h' ▸ hi)⟩

theorem Reserved.switchAt (h : Reserved c R u v W)
    (he : endsIn (free u v) e) (hc : c e≠col c u v) :
    Reserved c (swapIn c R e) u v W := by
  obtain ⟨f,hf,hh⟩ := h.pair
  refine ⟨exchange h.full e,⟨f,hf,.inr ⟨hh,fun h' => hc (h'.symm.trans (eqCol c hf))⟩⟩,
    h.left,h.right,fun H a b hH h₁ h₂ h₃ => Nat.le_trans (h.best H a b hH h₁ h₂ h₃) ?_⟩
  by_cases hr : R e
  · apply monoCount
    intro i hi
    by_cases h' : c i=c e
    · exact .inl (repInject h.full.1 hi hr h')
    exact .inr ⟨hi,h'⟩
  obtain ⟨i,hi,hc⟩ := h.full.2 e
  exact swapPreserve h.full hi hc he hr

def keeps (c : Coloring n) (R G : Graph n) (U : VSet n) (i : Nat) :=
  subgraph (induced (EvenForest.discard c G [i]) U) R

theorem Reserved.keepCore (hr : Reserved c R u v (outside U)) (hg : rep c G) :
    ∃ H, Reserved c H u v (outside U) ∧ keeps c H G U (col c u v) := by
  let B := induced (EvenForest.discard c G [col c u v]) U
  obtain ⟨_,⟨H,hH,rfl⟩,hm⟩ := attain
    (fun i => ∃ H, Reserved c H u v (outside U) ∧ size (fun j => B j ∧ H j)=i)
    (size B) ⟨_,R,hr,rfl⟩ (by rintro _ ⟨_,_,rfl⟩;exact monoSize (fun _ h => h.1))
  refine ⟨H,hH,?_⟩
  intro e he
  apply Classical.byContradiction
  intro hn
  have hu : endsIn (free u v) e := ⟨hr.freeSet _ he.2.1,hr.freeSet _ he.2.2⟩
  have h' := hH.switchAt hu (show c e≠col c u v by simpa using he.1.2)
  have hi : subgraph (fun f => B f ∧ H f) (fun f => B f ∧ swapIn c H e f) := by
    intro f hf
    exact ⟨hf.1,.inr ⟨hf.2,fun hx =>
      hn ((repInject hg.1 hf.1.1.1 he.1.1 hx) ▸ hf.2)⟩⟩
  exact Nat.not_lt_of_ge (hm _ ⟨_,h',rfl⟩)
    (sizeStrict hi ⟨he,.inl rfl⟩ (fun h => hn h.2))

theorem keepPath (hp : pathOn G S P) (hh : subgraph (induced G S) H) :
    pathOn H S P := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,fun i hi => hh _ ⟨hp.2.2.2 i hi,?_,?_⟩⟩
  · exact hp.2.2.1 _ (pathEnds hi _ (.inl rfl))
  exact hp.2.2.1 _ (pathEnds hi _ (.inr rfl))

theorem liftJoined (hc : connected G S) (hh : subgraph (induced G S) H) :
    connected H S := by
  refine ⟨hc.1,?_⟩
  intro x y hx hy
  obtain ⟨P,hp,hh',hl⟩ := hc.2 x y hx hy
  exact ⟨P,keepPath hp hh,hh',hl⟩

structure Preserved (c : Coloring n) (G : Graph n) (U : VSet n) (u v : Fin n)
    (R : Graph n) (L : VSet n) : Prop extends Reserved c R u v (outside U) where
  hold : keeps c R G U (col c u v)
  contains : inside U L
  part : component R (free u v) L
  clean : ∀ x y, L x → diffV (free u v) L y →
    ∀ e, induced R (diffV (free u v) L) e → c e≠col c x y


theorem Reserved.preserve (hr : Reserved c R u v (outside U)) (hg : rep c G)
    (hc : connected (EvenForest.discard c G [col c u v]) U) :
    ∃ H L, Preserved c G U u v H L := by
  let I (i : Nat) := ∃ H L, Reserved c H u v (outside U) ∧ keeps c H G U (col c u v) ∧
    inside U L ∧ inside L (free u v) ∧ connected H L ∧ card L=i
  obtain ⟨H,hH,hh⟩ := hr.keepCore hg
  obtain ⟨_,⟨T,L,hT,hk,hi,hl,ht,rfl⟩,hm⟩ := attain I n
    ⟨_,H,U,hH,hh,fun _ h => h,hr.freeSet,liftJoined hc hh,rfl⟩
    (by rintro _ ⟨_,_,_,_,_,_,_,rfl⟩;apply cardLe)
  have hmax (G' : Graph n) (hr' : Reserved c G' u v (outside U))
      (hh' : subgraph (induced T L) G') (x y) (hx : L x) (hy : free u v y)
      (he : adj G' x y) : L y := by
    apply Classical.byContradiction;intro hn
    have hsub : keeps c G' G U (col c u v) :=
      fun i h => hh' i ⟨hk i h,hi _ h.2.1,hi _ h.2.2⟩
    have hl' := addConnected (liftJoined ht hh') hx (adjSym he)
    have hprice := hm _ ⟨G',_,hr',hsub,fun _ h => .inr (hi _ h),
      fun _ h => h.elim (fun h => h.symm ▸ hy) (hl _),hl',rfl⟩
    rw [rootedCard hn] at hprice
    omega
  have ha : component T (free u v) L := ⟨hl,ht,hmax T hT (fun _ he => he.1)⟩
  refine ⟨T,L,hT,hk,hi,ha,?_⟩
  intro x y hx hy e he hcol
  obtain ⟨f,hf⟩ := getEdge (show x≠y from fun h => hy.2 (h ▸ hx))
  have hE : endsIn (free u v) f := by
    have := hl x hx
    have := hy.1
    rcases pairVertices hf with h|h <;> unfold endsIn <;> grind
  have hz : c f≠col c u v := by
    intro h
    obtain ⟨g,hg',hgt⟩ := hT.pair
    have h' := repInject hT.full.1 he.1 hgt
      (hcol.trans ((eqCol c hf).symm.trans (h.trans (eqCol c hg').symm)))
    have hd := he.2.1.1
    subst e
    rcases pairVertices hg' with h|h <;> unfold free at hd <;> grind
  have ht' : subgraph (induced T L) (swapIn c T f) := by
    intro i hi
    refine .inr ⟨hi.1,fun hh => ?_⟩
    have := repInject hT.full.1 hi.1 he.1 (hh.trans ((eqCol c hf).trans hcol.symm))
    subst i
    exact he.2.1.2 hi.2.1
  exact hy.2 (hmax _ (hT.switchAt hE hz) ht' x y hx hy.1 ⟨f,hf,.inl rfl⟩)

theorem reserveLocal (hr : Reserved c R u v (outside U))
    (hG : rep c G) (hne : x ≠ y) (hx : ¬U x) (hy : ¬U y) :
    UsesColors c ≤ countIn R (free u v) + deg G x + deg G y + 1 := by
  obtain ⟨e,he⟩ := getEdge hne
  have hh := hr.best _ x y (exchange hG e) ⟨e,he,.inl rfl⟩ hx hy
  have hm : countIn G (free x y) ≤ countIn (swapIn c G e) (free x y) + 1 :=
    swapSize hG.1 (endsIn (free x y)) e
  have h1 := eraseCount G (allV n) y
  rw [countAllEdges,repSize hG,degreeIn,inducedUniverse] at h1
  have h2 := eraseCount G (without (allV n) y) x
  rw [free_eq] at h2
  have h3 : degreeIn G (without (allV n) y) x ≤ deg G x :=
    cardMono (S:=neighbors (induced G (without (allV n) y)) x)
      (fun _ h => (indAdj.mp h).1)
  omega

theorem twoCheapest (ha : apart W A) (hw : 2≤card W) (G : Graph n) :
    ∃ x y,W x ∧ W y ∧ x≠y ∧
      (card (into G A x)+card (into G A y))*card W≤2*contacts G W A := by
  obtain ⟨_,_,hi,_,_⟩ := twoVerts hw
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := natMinimum (fun d => ∃ y,W y ∧ card (into G A y)=d) ⟨_,_,hi,rfl⟩
  obtain ⟨y,hy⟩ := cardPos (S:=without W x) (by have := removeOneCard hx;omega)
  obtain ⟨_,⟨z,hz,rfl⟩,hn⟩ := natMinimum
    (fun d => ∃ y,without W x y ∧ card (into G A y)=d) ⟨_,_,hy,rfl⟩
  have he := contactsMin (G:=G) (B:=A) (k:=card (into G A z))
    (show apart (without W x) A from fun _ h => ha _ h.1)
    (fun u hu => hn _ ⟨_,hu,rfl⟩)
  have hg := hm _ ⟨_,hz.1,rfl⟩
  have hs := removeOneCard hx
  have hh := Nat.mul_le_mul_right (card W-2) hg
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  have := Nat.mul_le_mul_left (card (into G A x)) hw
  have := Nat.mul_le_mul_left (card (into G A z)) hw
  have ht : card (into G A z)*card W=card (into G A z)*card (without W x)+card (into G A z) := by
    rw [←hs,Nat.mul_succ]
  refine ⟨x,z,hx,hz.1,hz.2.symm,?_⟩
  rw [contacts_step G ha hx,Nat.add_mul];omega

variable {s : Nat}
theorem Kept.localPrice (h : Kept c F q b η k s w G U W)
    (hr : Reserved c R u v (outside U)) :
    UsesColors c*w ≤ (countIn R (free u v)+2*(b+1-q)+1)*w+6*(q-1) := by
  obtain ⟨x,y,hx,hy,hne,hh⟩ := twoCheapest
    (show apart W (outside W) from fun _ h hh => hh h)
    (by rw [h.rows];have := h.wide;omega) G
  have h₁ (i) (hi : W i) : card (into G (outside W) i)=deg G i := by
    suffices into G (outside W) i=neighbors G i by rw [this];rfl
    funext j;apply propext;exact ⟨And.right,fun ha => ⟨fun hj => h.null _ _ hi hj ha,ha⟩⟩
  rw [h₁ x hx,h₁ y hy,h.rows] at hh
  have hz := Nat.mul_le_mul_right w
    (reserveLocal hr h.full hne (h.off _ hx) (h.off _ hy))
  have := h.paid
  grind

end
end MixedForest
