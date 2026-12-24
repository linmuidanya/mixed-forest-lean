import MixedForest.CutSeed

/-! # A prescribed exterior forest retaining the cut up to one representative -/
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


theorem exteriorStart (hr : rainbow c G) (ha : apart A B)
    (hk : antiRamsey (card B) J<countIn G B) :
    ∃ R, rep c R ∧ Packs R B J ∧ holes R A B ≤ holes G A B + 1 := by
  let T := bipart G A B
  have h₀ : rainbow c T := rainbowSub hr (fun _ h => h.1)
  have h₁ (e : Edge n) (he : G e) (hh : endsIn B e) : c e∉colors c T := by
    intro h
    obtain ⟨d,hd,hc⟩ := (memColors _).mp h
    have := repInject hr hd.1 he hc
    subst d
    exact hd.2.elim (fun h => ha _ h.1 hh.1) (fun h => ha _ h.2 hh.2)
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
  have h₅ : subgraph U (bipart R A B) := fun e he => ⟨h₄ _ (.inl he),he.1.2⟩
  refine ⟨R,hR,⟨ps,hp,hi,fun Q hQ e he => h₄ _ (.inr
    (List.mem_flatMap.mpr ⟨Q,hQ,he⟩))⟩,?_⟩
  have h₆ := discardLoss h₀ (allV n) [a]
  rw [countAllEdges,countAllEdges,List.length_singleton] at h₆
  have : size T≤size (bipart R A B)+1 := Nat.le_trans h₆ (Nat.add_le_add_right (monoSize h₅) 1)
  change contacts G A B≤contacts R A B+1 at this
  unfold holes;omega

theorem paletteOffHubs (hr : rep c G) (ha : card A=b) (hk : splitValue n b+k≤UsesColors c) :
    k+holes G A (outside A) ≤ countIn G (outside A) := by
  have ht := contactsAll G A
  rw [repSize hr,contacts_comm] at ht
  have hv := partCliqueBound G A
  have hs := splitExact (show b≤n by rw [←ha];exact cardLe _)
  have he := holesTotal G (show apart A (outside A) from fun _ h h' => h' h)
  have hh := congrArg (b * ·) (cardOutside A)
  rw [ha] at hv he hh
  have := twiceChoose b
  have := twiceChoose (b+1)
  grind


theorem hubsAndRows (h : fullCut G A B)
    (hU : inside U A) (hA : card A=k+card U) (hB : card A+1≤card B) :
    ∃ V W, inside V B ∧ card V=card U ∧ Packs G W [2*k+1] ∧
       inside W (unionV A B) ∧ apart W (unionV U V) := by
  obtain ⟨V,hV,hv⟩ := smallerSet (A:=B) (k:=card U) (by omega)
  have hm := cardSubtract hV
  have hl := cardSubtract hU
  obtain ⟨Z,hZ,hz⟩ := smallerSet (A:=diffV B V) (k:=k+1) (by omega)
  have hw : inside Z B := fun _ hu => (hZ _ hu).1
  obtain ⟨i,hi⟩ := cardPos (show 0<card Z by omega)
  have hu : inside (diffV A U) A := diff_in _ _
  obtain ⟨P,hP,_,hp⟩ := startFull G hi (h.small hu hw) (by omega) (by omega)
  refine ⟨V,_,hV,hv,Packs.single hP (by omega),?_,?_⟩
  · intro i hh;exact hh.elim (fun hz => .inr (hw i hz)) (fun ha => .inl ha.1)
  intro i hi hh
  rcases hi with hz|ha <;> rcases hh with ha'|hb'
  · exact h.apart _ (hU _ ha') (hw _ hz)
  · exact (hZ _ hz).2 hb'
  · exact ha.2 ha'
  exact h.apart _ ha.1 (hV _ hb')

theorem seedSupports (h : fullCut G A B) (hA : card A=k+m)
    (hB : card A+1≤card B)
    (hp : pathOn G (allV n) P) (hd : apart (verts P) (unionV A B))
    (hv : P.getLast?=some v) (he : adj G v x) (hx : A x) :
    Packs G (allV n) [2*k+1,P.length+2*m] := by
  by_cases hm : m=0
  · obtain ⟨Z,hZ,hz⟩ := smallerSet (A:=B) (k:=k+1) (by omega)
    obtain ⟨j,hj⟩ := cardPos (show 0<card Z by omega)
    obtain ⟨Q,hQ,_,hl⟩ := startFull G hj (h.small (fun _ h => h) hZ) (by omega) (by omega)
    have hh := pairOfPaths hQ hp (by
      intro i hi hh
      exact hd i hh ((hQ.2.2.1 _ hi).elim (fun h => .inr (hZ i h)) .inl))
    rw [show Q.length=2*k+1 by omega] at hh
    rwa [show P.length+2*m=P.length by omega]
  obtain ⟨U₀,h₀,h₁⟩ := smallerSet (A:=without A x) (k:=m-1)
    (by have := removeOneCard hx;omega)
  let U := plusRoot U₀ x
  have hU : inside U A := fun _ hi => hi.elim (fun he => he.symm ▸ hx) (fun hi => (h₀ _ hi).1)
  have hu : card U=m := by
    have := rootedCard (A:=U₀) (v:=x) (fun h => (h₀ _ h).2 rfl)
    unfold U;omega
  obtain ⟨V,W,hV,hv',hW,hw,hD⟩ := hubsAndRows h hU (show card A=k+card U by omega) hB
  obtain ⟨Q,hQ,hq,hl⟩ := startFull G (show U x from .inl rfl)
    (h.small hU hV).symm (by omega) (by omega)
  have hPQ := joinedPath (vertexSupport hp) hQ hv hq he
    (fun i hi hh => hd i hi (hh.imp (hU i) (hV i)))
    (fun _ _ => trivial) (fun _ _ => trivial)
  have hsep : apart W (verts (P++Q)) := by
    intro i hi hh
    exact (List.mem_append.mp hh).elim (fun hh => hd i hh (hw i hi))
      (fun hh => hD i hi (hQ.2.2.1 i hh))
  exact (hW.append (Packs.single (vertexSupport hPQ) (by rw [List.length_append];omega))
    hsep).mono fun _ _ => trivial


theorem doublePrefix (h : fullCut G A B) (hA : card A=k+m+d)
    (hB : card A+1≤card B) (hm : 1≤m) (hd : 1≤d)
    (hp : pathOn G (allV n) P) (hq : pathOn G (allV n) Q)
    (hdp : apart (verts P) (unionV A B)) (hdq : apart (verts Q) (unionV A B))
    (hpq : apart (verts P) (verts Q))
    (hu : P.getLast?=some u) (hv : Q.getLast?=some v)
    (he : adj G u x) (hf : adj G v y) (hx : A x) (hy : A y) (hne : x≠y) :
    Packs G (allV n) [2*k+1,P.length+2*m,Q.length+2*d] := by
  have h₀ := removeOneCard hx
  have h₁ := removeOneCard (show without A x y from ⟨hy,hne.symm⟩)
  obtain ⟨U₀,h₀',h₁'⟩ := smallerSet (A:=without (without A x) y) (k:=m+d-2) (by omega)
  let U := plusRoot (plusRoot U₀ x) y
  have hU : inside U A := by
    rintro i (rfl|rfl|h')
    · exact hy
    · exact hx
    exact (h₀' _ h').1.1
  have hl : card U=m+d := by
    have := rootedCard (A:=U₀) (v:=x) (fun h => (h₀' _ h).1.2 rfl)
    have := rootedCard (A:=plusRoot U₀ x) (v:=y) (fun h =>
      h.elim hne.symm (fun h => (h₀' _ h).2 rfl))
    unfold U;omega
  obtain ⟨V,W,hV,hv',hW,hw,hD⟩ := hubsAndRows h hU (show card A=k+card U by omega) hB
  obtain ⟨L,D,hL,hD',hLD,hli,hdi,hx',hy',hl',hd'⟩ := twoBeginnings (S:=allV n)
    (h.small hU hV).symm (fun _ _ => trivial) (fun _ _ => trivial) hv'
    (show U x from .inr (.inl rfl)) (show U y from .inl rfl) hne hm (by omega)
  have hvu : inside (unionV V U) (unionV A B) := fun i hi =>
    hi.elim (fun hh => .inr (hV i hh)) (fun hh => .inl (hU i hh))
  have hpl : apart (verts P) (verts L) := fun i hi hj => hdp i hi (hvu i (hli i hj))
  have hqd : apart (verts Q) (verts D) := fun i hi hj => hdq i hi (hvu i (hdi i hj))
  have h₃ := joinedPath (vertexSupport hp) (vertexSupport hL) hu hx' he hpl
    (S:=allV n) (fun _ _ => trivial) (fun _ _ => trivial)
  have h₄ := joinedPath (vertexSupport hq) (vertexSupport hD') hv hy' hf hqd
    (S:=allV n) (fun _ _ => trivial) (fun _ _ => trivial)
  have h₅ : apart (verts (P++L)) (verts (Q++D)) := by
    intro i ha hb
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    · exact hpq _ ha hb
    · exact hdp _ ha (hvu _ (hdi _ hb))
    · exact hdq _ hb (hvu _ (hli _ ha))
    exact hLD _ ha hb
  have h₆ := (Packs.single (vertexSupport h₃) (k:=P.length+2*m) (by simp [hl'])).append
    (Packs.single (vertexSupport h₄) (k:=Q.length+2*d) (by rw [List.length_append];omega)) h₅
  have h₇ : apart W (unionV (verts (P++L)) (verts (Q++D))) := by
    intro i hi hh
    have h' : ¬unionV V U i := fun hu => hD i hi (Or.symm hu)
    rcases hh with hp'|hq'
    · exact (List.mem_append.mp hp').elim (fun hh => hdp _ hh (hw i hi)) (fun h => h' (hli _ h))
    exact (List.mem_append.mp hq').elim (fun hh => hdq _ hh (hw i hi)) (fun h => h' (hdi _ h))
  exact (hW.append h₆ h₇).mono fun _ _ => trivial

end
end MixedForest
