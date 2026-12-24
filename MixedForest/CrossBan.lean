import MixedForest.HighPrice

/-! # A new representative that keeps all but one of the crossing edges -/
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

structure Changed (G : Graph n) (A : VSet n) (R : Graph n) : Prop where
  total : holes R A (outside A)≤holes G A (outside A)+1
  fromHub : ∀ S,inside S (outside A) → ∀ i,A i → card (into G S i)≤card (into R S i)+1
  fromRow : ∀ y,outside A y → card (into G A y)≤card (into R A y)+1

theorem sameRep (G : Graph n) (A : VSet n) : Changed G A G :=
  ⟨by omega,fun _ _ _ _ => by omega,fun _ _ => by omega⟩

theorem afterCross (hr : rainbow c G)
    (hd : subgraph (EvenForest.discard c (bipart G A (outside A)) [a]) R) :
    Changed G A R := by
  let T := bipart G A (outside A)
  have ht : rainbow c T := rainbowSub hr (fun _ h => h.1)
  have hc : bipart T A (outside A)=T := by
    funext e;apply propext;unfold T bipart;grind
  constructor
  · have h := (afterSingleColor ht hd A (outside A)).1
    unfold holes contacts at *
    rwa [hc] at h
  · intro S hs i hi
    apply Nat.le_trans _ ((afterSingleColor ht hd A S).2 i)
    apply cardMono
    rintro y ⟨hy,e,he,hg⟩
    refine ⟨hy,e,he,hg,?_⟩
    rcases pairVertices he with ⟨hx,hz⟩|⟨hx,hz⟩ <;> rw [hx,hz]
    · exact .inl ⟨hi,hs _ hy⟩
    exact .inr ⟨hs _ hy,hi⟩
  intro y hy
  apply Nat.le_trans _ ((afterSingleColor ht hd (outside A) A).2 y)
  apply cardMono
  rintro i ⟨hi,e,he,hg⟩
  refine ⟨hi,e,he,hg,?_⟩
  rcases pairVertices he with ⟨hx,hz⟩|⟨hx,hz⟩ <;> rw [hx,hz]
  · exact .inr ⟨hy,hi⟩
  exact .inl ⟨hi,hy⟩

theorem keepCross (hr : rainbow c G) (hy : inside B (outside A))
    (hk : antiRamsey (card B) J<countIn G B) :
    ∃ R, rep c R ∧ Packs R B J ∧ Changed G A R := by
  let T := bipart G A (outside A)
  have h₀ : rainbow c T := rainbowSub hr (fun _ h => h.1)
  have h₁ (e : Edge n) (he : G e) (hh : endsIn B e) : c e∉colors c T := by
    intro h
    obtain ⟨d,hd,hc⟩ := (memColors _).mp h
    have := repInject hr hd.1 he hc
    subst d
    exact hd.2.elim (fun h => hy _ hh.1 h.1) (fun h => hy _ hh.2 h.2)
  obtain ⟨ps,hp,hi,hc,hs⟩ := coalescedCopy (L₀:=colors c T) hr
    (fun e _ he he' _ _ hh => (h₁ e he he' hh).elim) hk
  let L := ps.flatMap pathEdges
  obtain ⟨a,ha'⟩ : ∃ a, ∀ i, i∈colors c T → i∈L.map c → i=a := by
    by_cases he : ∃ i, i∈colors c T ∧ i∈L.map c
    · obtain ⟨i,hi,hj⟩ := he
      exact ⟨i,fun j hj' hk' => hs j i hj' hi hk' hj⟩
    exact ⟨0,fun i hi hj => (he ⟨i,hi,hj⟩).elim⟩
  let U := EvenForest.discard c T [a]
  have h₂ (e f : Edge n) (he : U e) (hf : f∈L) (hcol : c e=c f) : False :=
    he.2 (List.mem_singleton.mpr (ha' _ ((memColors _).mpr ⟨e,he.1,rfl⟩)
      (List.mem_map.mpr ⟨f,hf,hcol.symm⟩)))
  have h₃ : rainbow c (fun e => U e ∨ e∈L) := by
    apply rainbowOf
    intro e f he hf hcol
    rcases he with he|he <;> rcases hf with hf|hf
    · exact repInject h₀ he.1 hf.1 hcol
    · exact (h₂ _ _ he hf hcol).elim
    · exact (h₂ _ _ hf he hcol.symm).elim
    · exact injectList hc he hf hcol
  obtain ⟨R,hR,h₄⟩ := extendRainbow h₃
  refine ⟨R,hR,⟨ps,hp,hi,fun Q hQ e he => h₄ _ (.inr
    (List.mem_flatMap.mpr ⟨Q,hQ,he⟩))⟩,afterCross (a:=a) hr (fun _ h => h₄ _ (.inl h))⟩


def enabled (G : Graph n) (A : VSet n) (x : Fin n) := 3≤card (into G A x)

theorem edgeStarts (hx : S x) (hy : S y) (hu : S u) (hv : S v)
    (hxy : adj G x y) (huv : adj G u v)
    (hxu : x≠u) (hxv : x≠v) (hyu : y≠u) (hyv : y≠v)
    (hy' : 2≤card (into G A y)) (hv' : 2≤card (into G A v)) :
    Starts G A S (allV n) 0 := by
  obtain ⟨i,j,hi,hj,hn⟩ := distinctTwo (A:=into G A y) (B:=into G A v)
    (by omega) (by omega) (by omega)
  exact .two hx hy hu hv hxy huv hxu hxv hyu hyv hi.2 hj.2 hi.1 hj.1 trivial trivial hn

theorem enabledStarts (hr : rep c G) (hy : inside Y (outside A))
    (he : inside Y (enabled G A)) (hη : η≤1) (hs : 5≤card Y) (hx : 2+η≤countIn G Y) :
    ∃ R, rep c R ∧ Starts R A Y (allV n) η ∧ Changed G A R := by
  have hh (R : Graph n) (h : Changed G A R) (y) (hy' : Y y) : 2≤card (into R A y) := by
    have ht := h.fromRow _ (hy _ hy')
    have hu : 3≤card (into G A y) := he _ hy'
    omega
  by_cases h : η=1
  · subst η
    obtain ⟨R,hR,⟨ps,⟨hL,hd⟩,hi,hg⟩,hc⟩ := keepCross hr.1 hy (J:=[4])
      (Nat.lt_of_le_of_lt (shortFour hs) (by omega))
    rcases ps with _|⟨P,_|⟨_,_⟩⟩ <;> simp at hL
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd hi
    have hp : pathOn R Y P := ⟨List.ne_nil_of_length_pos (by omega),hd,hi,hg _ (by simp)⟩
    obtain ⟨i,hi',ha⟩ := cardPos (Nat.lt_of_lt_of_le (by decide : 0<2)
      (hh R hc _ (hi _ (List.getLast_mem hp.1))))
    exact ⟨R,hR,.four hp hL (List.getLast?_eq_some_getLast hp.1) ha hi' trivial,hc⟩
  have : η=0 := by omega
  subst η
  have hl : antiRamsey (card Y) [2,2]=1 := by
    have := antiRamsey_matching (card Y) 2 (by decide) (by omega)
    simpa [matchingValue,show card Y≠4 by omega] using this
  obtain ⟨R,hR,⟨ps,⟨hL,hd⟩,hi,hg⟩,hc⟩ := keepCross hr.1 hy (J:=[2,2]) (by omega)
  rcases ps with _|⟨P,_|⟨Q,_|⟨_,_⟩⟩⟩ <;> simp at hL
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd hi
  have hP := hg P (by simp);have hQ := hg Q (by simp)
  rcases P with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp at hL
  rcases Q with _|⟨u,_|⟨v,_|⟨_,_⟩⟩⟩ <;> simp at hL
  have h1 := indexAdj (i:=0) (x:=x) (y:=y) hP (List.nodup_append.mp hd).1 rfl rfl
  have h2 := indexAdj (i:=0) (x:=u) (y:=v) hQ (List.nodup_append.mp hd).2.1 rfl rfl
  have hy' : Y y := hi _ (by simp [verts])
  have hv' : Y v := hi _ (by simp [verts])
  simp at hd
  exact ⟨R,hR,edgeStarts (hi _ (by simp [verts])) hy' (hi _ (by simp [verts])) hv'
    h1 h2 (by grind) (by grind) (by grind) (by grind) (hh R hc _ hy') (hh R hc _ hv'),hc⟩


theorem fourNeighbors (hr : rep c G) (hη : η≤1)
    (hy : inside Y (outside A)) (he : inside Y (enabled G A))
    (hi : outside A i) (hk : 4≤card (into G Y i)) :
    ∃ R, rep c R ∧ Starts R A (outside A) (allV n) η ∧ Changed G A R := by
  obtain ⟨x,y,hx,hy',hne⟩ := twoVerts (A:=into G Y i) (by omega)
  obtain ⟨R,hR,ha,hs⟩ := prescribe hr (L:=[(x,y)]) (by simp [hne]) (by simp)
  have hxy : adj R x y := ha (x,y) (by simp)
  change subgraph (EvenForest.discard c G [col c x y]) R at hs
  have hh := (afterSingleColor hr.1 hs A Y).2 i
  obtain ⟨u,hu,hux,huy⟩ := moreThanTwoRows (S:=into R Y i) (by omega) x y
  have ch : Changed G A R :=
    afterCross (a:=col c x y) hr.1 (fun _ h => hs _ ⟨h.1.1,h.2⟩)
  have good (z) (hz : Y z) : 2≤card (into R A z) := by
    have := ch.fromRow z (hy z hz)
    have : 3≤card (into G A z) := he _ hz
    omega
  refine ⟨R,hR,?_,ch⟩
  by_cases h : η=0
  · subst η
    exact edgeStarts (hy _ hx.1) (hy _ hy'.1) hi (hy _ hu.1)
      hxy hu.2 (adjNe hx.2).symm hux.symm (adjNe hy'.2).symm huy.symm
      (good _ hy'.1) (good _ hu.1)
  have : η=1 := by omega
  subst η
  obtain ⟨j,hj,hju⟩ := cardPos (Nat.lt_of_lt_of_le (by decide : 0<2) (good _ hu.1))
  by_cases h : col c i y≠col c x y
  · have hiy := adjAfterOne hs hy'.2 h
    exact .four (path4 (hy _ hx.1) (hy _ hy'.1) hi (hy _ hu.1) hxy
      (adjSym hiy) hu.2 (adjNe hx.2).symm hux.symm huy.symm) rfl rfl hju hj trivial
  have hix := adjAfterOne hs hx.2 (fun hc =>
    hne (spokeUnique hr.1 hx.2 hy'.2 (hc.trans (not_not.mp h).symm)))
  exact .four (path4 (hy _ hy'.1) (hy _ hx.1) hi (hy _ hu.1) (adjSym hxy)
    (adjSym hix) hu.2 (adjNe hy'.2).symm huy.symm hux.symm) rfl rfl hju hj trivial

end
end MixedForest
