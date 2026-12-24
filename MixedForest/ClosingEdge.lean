import MixedForest.FullPair

/-! # Closing an opening whose two ends avoid all regular middles -/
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


theorem Orbit.adjacentOrientation (h : Orbit G S C f) (ha : adj (cycleGraph C) i j) :
    f i=j ∨ f j=i := by
  obtain ⟨e,he,hg⟩ := ha
  obtain ⟨t,a,b,ha,hb,hm⟩ := edgeIndex (P:=C++C.take 1) hg
  have hv := h.next
  have hm' : f a=b := by
    cases C with
    | nil => simp [cycleGraph,pathGraph,onEdges,pathEdges] at hg
    | cons z C =>
      change ((z::C)++[z])[t]?=some a at ha
      change (C++[z])[t]?=some b at hb
      have ht := (List.getElem?_eq_some_iff.mp hb).choose
      simp at ht
      rw [List.getElem?_append_left (by simp;omega)] at ha
      rw [←show (z::C).map f=C++[z] from hv,List.getElem?_map,ha] at hb
      simpa using hb
  have := pairVertices he
  have := pairVertices hm
  grind

theorem minFromMissing (h : S i) (hm : missing G S≤k) :
    card S≤card (into G S i)+k+1 := by
  have hs : inside (verts [i]) S := fun z hz => (List.mem_singleton.mp hz).symm ▸ h
  have hh := lowCharge (G:=G) hs (k:=degreeIn G S i) (fun z hz =>
    by rw [List.mem_singleton.mp hz];omega)
  have h₁ := cardSubtract hs
  have ht := partCliqueBound G (diffV S (verts [i]))
  have ha : card (verts [i])=1 := cardList (p:=[i]) (by simp)
  have hx := missingEq G S
  rw [ha,Nat.mul_one] at hh
  rw [ha,Nat.add_comm] at h₁
  rw [←h₁,nextChoose] at hx
  rw [intoEq G h]
  omega

theorem hitsOnOpening (hr : rep c G) (e : Edge n)
    (ha : inside A (verts P)) (hi : A i) (hm : missing G A≤k) :
    card A ≤ hits (neighbors (swapIn c G e) i) P + k + 2 := by
  have he := degreeBanIn hr.1 i A [c e]
  have hx := minFromMissing hi hm
  rw [intoEq G hi] at hx
  have hg : card (into (EvenForest.discard c G [c e]) A i) ≤
      card (into (swapIn c G e) A i) := by
    apply cardMono
    rintro z ⟨hz,a,hh,ht,ho⟩
    exact ⟨hz,a,hh,.inr ⟨ht,by simpa using ho⟩⟩
  rw [intoEq _ hi] at hg
  have := hitsInto (G:=swapIn c G e) (x:=i) ha
  rw [List.length_cons,List.length_nil] at he
  omega

theorem equalSupport (h : inside A B) (he : card A=card B) : A=B := by
  funext i
  apply propext
  refine ⟨h i,fun hi => ?_⟩
  apply Classical.byContradiction;intro hn
  have hh := cardSubtract h
  have hu : 0<card (diffV B A) := by
    have := removeOneCard (X:=diffV B A) (x:=i) ⟨hi,hn⟩;omega
  omega


theorem outsideHead (hp : pathOn G (allV n) P) (ha : adj G x y)
    (hx : x∉P) (hy : y∉P) (he : P.head?=some i ∨ P.getLast?=some i)
    (hi : adj G x i) : hasPath G (allV n) (P.length+2) := by
  obtain ⟨Q,hq,hh,hz⟩ : ∃ Q, pathOn G (allV n) Q ∧ P.Perm Q ∧ Q.head?=some i := by
    rcases he with h|h
    · exact ⟨_,hp,.refl _,h⟩
    · exact ⟨_,pathReverse hp,(List.reverse_perm _).symm,List.head?_reverse.trans h⟩
  have hh' := pathPrepend hq hz hi trivial (fun h => hx (hh.mem_iff.mpr h))
  have ht := pathPrepend hh' rfl (adjSym ha) trivial (by
    intro h;exact (List.mem_cons.mp h).elim (adjNe ha).symm (fun he => hy (hh.mem_iff.mpr he)))
  exact ⟨_,ht,by simp [hh.length_eq]⟩

theorem RimCase.noDenseCut (h : RimCase c F q b η G C x f p w μ E)
    (hs : inside A (verts C)) (hm : missing G A≤k)
    (hsize : C.length+2*k+4≤2*card A)
    (hc : ∀ i j, i∈C → ¬A i → adj (cycleGraph C) i j → adj G x j) :
    False := by
  have hr := h.model
  have hx := h.peak.2.1
  obtain ⟨y,hy,hn⟩ := h.second
  obtain ⟨e,he⟩ := pairExists hn
  obtain ⟨a,ha,heq⟩ := hr.2 e
  have hh : e∈edgeBetween x y := by simp [he]
  have h₀ := noStringOf h.mixed h.avoids
  rw [←h.space.2.2.1] at h₀
  have hh' := pairOnRim hr h.orbit.best.1 hx hy hn
    (by rw [←h.count];exact h.many) h₀ hh ha heq
  obtain ⟨P,i,j,hP,hp,hi,hj,hg⟩ := openAtEdge h.orbit.best.1 hh'
  have hL := hp.length_eq
  have hl : 3≤P.length := hL ▸ h.orbit.best.1.1
  have ht := endNotAdjacent hP.2.1 hl hi hj hg
  have hq : pathOn (swapIn c G e) (allV n) P := by
    refine ⟨hP.1,hP.2.1,hP.2.2.1,?_⟩
    intro z hz
    have hr' := hP.2.2.2 _ hz
    exact .inr ⟨hr',fun hh => ht (repInject hr.1 hr' ha (hh.trans heq.symm) ▸ hz)⟩
  have hF : adj (swapIn c G e) x y := ⟨e,hh,.inl rfl⟩
  have hx' : x∉P := fun h' => hx (hp.mem_iff.mpr h')
  have hy' : y∉P := fun h' => hy (hp.mem_iff.mpr h')
  have hj' : adj (cycleGraph C) j i := ⟨a,hg,hh'⟩
  rw [hL] at h₀
  apply h₀ _ (exchange hr e)
  by_cases h₁ : A i
  · by_cases h₂ : A j
    · have hs' : inside A (verts P) := by rw [←permSupport hp];exact hs
      have ht' := hitsOnOpening hr e hs' h₁ hm
      have ht'' := hitsOnOpening hr e hs' h₂ hm
      obtain ⟨Q,hQ,hq'⟩ := closeHits (vertexSupport hq) hi hj hl (by omega)
      have hE := equalSupport hQ.2.2.1 (by rw [cardList hQ.2.1,cardList hP.2.1,hq'])
      have hG : cycleOn (swapIn c G e) (allV n) Q :=
        ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩
      obtain ⟨z,hz,ha'⟩ := h.attached x hx
      rw [←hq']
      rw [←permSupport hp] at hE
      exact attachTwice hG (fun h' => hy (show verts C y by rw [←hE];exact h'))
        (fun h' => hx (show verts C x by rw [←hE];exact h')) (show verts Q z by rw [hE];exact hz)
        (adjSym hF) (preserveOutside hr ha heq hh' hx ha')
    exact outsideHead hq hF hx' hy' (.inl hi)
      (preserveOutside hr ha heq hh' hx (hc j i (hp.mem_iff.mpr (List.mem_of_getLast? hj)) h₂ hj'))
  exact outsideHead hq hF hx' hy' (.inr hj)
    (preserveOutside hr ha heq hh' hx (hc i j (hp.mem_iff.mpr (List.mem_of_head? hi)) h₁ (adjSym hj')))


/-- Every missing pair outside the regular middles is additional to the
charge paid by deleting them. -/
theorem RimCase.trim (h : RimCase c F q b η G C x f p w μ E)
    (ha : A=into G (verts C) x) (hB : B=forward f A)
    (hg : ∀ i∈C, f (g i)=i)
    (hc : EndsCharge G (verts C) A B (forward g A) p)
    (hU : U=diffV B (diffV B (forward g A))) :
    ∃ d, card U+d=C.length ∧
      countIn G (verts C) ≤ chooseTwo d+p*card U ∧
      (C.length+6≤2*d → countIn G (verts C)+2≤chooseTwo d+p*card U) := by
  have hi : inside U (verts C) := by
    rw [hU];exact fun _ h => hc.inI _ h.1
  have ht := cardSubtract hi
  rw [cardList h.orbit.best.1.2.1] at ht
  have hr (i) (hi : U i) : B i ∧ forward g A i := by
    rw [hU] at hi
    exact ⟨hi.1,Classical.byContradiction fun h' => hi.2 ⟨hi.1,h'⟩⟩
  have he := lowCharge (G:=G) (k:=p) hi (fun i hh => by
    rw [←intoEq G (hi i hh)];exact hc.regular i (hr i hh).1 (hr i hh).2)
  have hm := missingEq G (diffV (verts C) U)
  refine ⟨_,ht,by omega,?_⟩
  intro hsize
  apply Nat.le_of_not_gt
  intro h'
  apply h.noDenseCut (A:=diffV (verts C) U) (k:=1) (fun _ h => h.1) (by omega) (by omega)
  intro i j hh hn hj
  have hui : U i := Classical.byContradiction (fun h => hn ⟨hh,h⟩)
  obtain ⟨h₁,h₂⟩ := hr i hui
  rw [hB] at h₁
  subst A
  obtain ⟨a,ha,hfa⟩ := h₁
  obtain ⟨b,hb,hfb⟩ := h₂
  rcases h.orbit.adjacentOrientation hj with h₀|h₀
  · rw [←h₀,←hfb,hg b hb.1]
    exact hb.2
  · have hjc : j∈C := by
      obtain ⟨e,hh,ht⟩ := hj
      have hi' := endsCycle ht
      rcases pairVertices hh with h|h
      · exact h.2 ▸ hi'.2
      · exact h.1 ▸ hi'.1
    have he := h.orbit.inject hjc ha.1 (h₀.trans hfa.symm)
    exact he.symm ▸ ha.2

end
end MixedForest
