import MixedForest.LowMatching

/-! # Joining two components with disjoint extensions -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d l : Nat} {C : VSet n}

/-- The same one-edge budget holds simultaneously for every subset on either side. -/
theorem jointBanFlex (hr : rep c G) (hap : apart B C) {i : Nat}
    (hsub : subgraph (EvenForest.discard c G [i]) R) :
    ∃ a b, a+b ≤ 1 ∧ (∀ U, inside U B → ∀ x, degreeIn G U x ≤ degreeIn R U x+a) ∧
      (∀ U, inside U C → ∀ y, degreeIn G U y ≤ degreeIn R U y+b) := by
  have h1 (V : VSet n) (x : Fin n) : degreeIn G V x ≤ degreeIn R V x + 1 :=
    Nat.le_trans (degreeBanIn hr.1 x V [i])
      (Nat.add_le_add_right (degreeMono (fun _ h => h) (fun e h _ => hsub e h) x) _)
  by_cases hl : ∃ e, G e ∧ endsIn B e ∧ c e=i
  · obtain ⟨e,he,heB,hc⟩ := hl
    refine ⟨1,0,by decide,fun V _ => h1 V,fun V hv x => degreeMono (S:=V) (fun _ h => h) ?_ x⟩
    intro f hf hfC
    refine hsub f ⟨hf,?_⟩
    intro hh
    have heq := repInject hr.1 hf he ((List.mem_singleton.mp hh).trans hc.symm)
    subst f
    exact hap _ heB.1 (hv _ hfC.1)
  exact ⟨0,1,by decide,fun V hv x => degreeMono (S:=V) (fun _ h => h)
    (fun e he heB => hsub e ⟨he,fun hh => hl ⟨e,he,⟨hv _ heB.1,hv _ heB.2⟩,
      List.mem_singleton.mp hh⟩⟩) x,fun V _ => h1 V⟩

def armSet (G : Graph n) (S T B A : VSet n) : VSet n := fun x =>
  A x ∨ (¬S x ∧ ∃ u, A u ∧ T u ∧ ¬B u ∧ adj G u x)

theorem NearRegular.armsApart (h : NearRegular G d S T B) (ha : inside A S) (hc : inside C S)
    (he : apart A C) : apart (armSet G S T B A) (armSet G S T B C) := by
  rintro x (hx|⟨hx,u,hu,hu',hu'',ha'⟩) (hy|⟨hy,v,hv,hv',hv'',hc'⟩)
  · exact he _ hx hy
  · exact hy (ha _ hx)
  · exact hx (hc _ hy)
  have := h.separate _ _ _ (ha _ hu) hu' hu'' (hc _ hv) hv' hv'' hx ha' hc'
  subst v
  exact he _ hu hv

theorem NearRegular.arm (h : NearRegular G d S T B) (hd : 4 ≤ d)
    (hc : component G S A) (hx : A x)
    (hchoice : ∀ v, A v → B v → B x)
    (ha : l ≤ 1) (hl : ∀ U, inside U (armSet G S T B A) → ∀ v, degreeIn G U v ≤ degreeIn R U v+l) :
    ∃ P, pathOn R (armSet G S T B A) P ∧ P.head? = some x ∧ d+1 ≤ P.length+l := by
  let V := armSet G S T B A
  have hi : inside A V := fun _ h => .inl h
  obtain ⟨y,k,hp,hm⟩ := getPinned R hx
  have hh := hp.degree hm
  have hy := hp.mem
  have hy' := hc.1 _ hy
  have he := hl A hi y
  rw [componentDegree hc hy] at he
  have hne : x≠y := hp.ne (by have := h.floor _ hy';omega)
  have hb : ¬B y := fun hb => hne (equalSingle (hchoice y hy hb) hb h.small)
  have := h.mild y hy' hb
  obtain ⟨P,hP,hhd,hend,rfl⟩ := hp
  by_cases hℓ : d+1≤P.length+l
  · exact ⟨P,pathWiden hP hi,hhd,hℓ⟩
  have ht : T y := Classical.byContradiction fun ht => by have := h.regular _ hy' ht;omega
  have hv : d ≤ degreeIn G V y := by
    apply Nat.le_trans (h.total _ hy')
    apply cardMono
    intro z hz
    apply indAdj.mpr
    refine ⟨hz,hi _ hy,?_⟩
    by_cases h' : S z
    · exact .inl (hc.2.2 y z hy h' hz)
    exact .inr ⟨h',y,hy,ht,hb,hz⟩
  have hg := hl V (fun _ h => h) y
  have ht' : inside (neighbors (induced R A) y) (neighbors (induced R V) y) := by
    intro z hz
    exact indAdj.mpr ⟨(indAdj.mp hz).1,hi _ hy,hi _ (indAdj.mp hz).2.2⟩
  have hs := cardSubtract ht'
  change degreeIn R A y + _ = degreeIn R V y at hs
  obtain ⟨z,hz,hn⟩ := cardPos (S:=diffV (neighbors (induced R V) y) (neighbors (induced R A) y)) (by omega)
  have hq := indAdj.mp hz
  refine ⟨P++[z],pathSnoc (pathWiden hP hi) hend hq.1 hq.2.2 ?_,by simp [hhd],by simp;omega⟩
  exact fun h => hn (indAdj.mpr ⟨hq.1,hy,hP.2.2.1 z h⟩)

theorem NearRegular.join (h : NearRegular G d S T B) (hd : 4 ≤ d) (hr : rep c G)
    (hb : component G S A) (hc : component G S C) (hap : apart A C) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
  obtain ⟨x,hx,hpx⟩ := preferredEnd (T:=B) hb.2.1.1
  obtain ⟨y,hy,hpy⟩ := preferredEnd (T:=B) hc.2.1.1
  have hne : x≠y := fun h => hap _ hx (h.symm ▸ hy)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  have hs := h.armsApart hb.1 hc.1 hap
  obtain ⟨a,b,hab,hl,hr'⟩ := jointBanFlex hr hs (i:=shade c (x,y)) hsub
  obtain ⟨P,hP,hx',hp⟩ := h.arm hd hb hx hpx (by omega) hl
  obtain ⟨Q,hQ,hy',hq⟩ := h.arm hd hc hy hpy (by omega) hr'
  have hh := kpJoin (S:=allV n) (pathWiden (vineReversePath hP) (fun _ _ => trivial))
    (pathWiden hQ (fun _ _ => trivial)) (List.getLast?_reverse.trans hx') hy'
    (ha (x,y) (by simp)) (fun _ h1 h2 => hs _ (hP.2.2.1 _ (List.mem_reverse.mp h1)) (hQ.2.2.1 _ h2))
  exact ⟨R,hR,pathLengthDown hh (by omega) (by simp;omega)⟩


end
end MixedForest
