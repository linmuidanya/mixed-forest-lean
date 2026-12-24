import MixedForest.TwoSegments

/-! # Paying a single actual exterior color on two arcs -/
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


theorem holdTwo {e : Edge n} (hr : rep c G)
    (ha : adj G x i) (hb : adj G y j)
    (hx : x≠y ∨ i≠j) (hi : x≠j) :
    adj (swapIn c G e) x i ∨ adj (swapIn c G e) y j := by
  obtain ⟨a,ha,hm⟩ := ha
  obtain ⟨b,hb,hn⟩ := hb
  by_cases h₁ : c a=c e
  · exact .inr ⟨b,hb,.inr ⟨hn,fun h₂ => by
      have he := repInject hr.1 hm hn (h₁.trans h₂.symm)
      subst b;have := pairVertices ha;have := pairVertices hb;grind⟩⟩
  exact .inl ⟨a,ha,.inr ⟨hm,h₁⟩⟩

theorem noCycleBan {e : Edge n} (hr : rep c R) (hrG : subgraph G R) (ho : Orbit G (allV n) C f)
    (hc : cycleOn (swapIn c R e) (allV n) C)
    (hx : x∉C) (hy : y∉C) (hz : z∉C)
    (h₁ : x≠y) (h₂ : x≠z) (he : adj (swapIn c R e) y z)
    (hl : C.length=k+m) (hk : 0<k) (hm : 0<m) (hk' : k%2=0) (hm' : m%2=0)
    (hd : C.length=2*card (into G (verts C) x))
    (ha : inside (into G (verts C) y) (into G (verts C) x))
    (hb : 2≤card (into G (verts C) y)) :
    Packs (swapIn c R e) (allV n) [k+2,m+1] := by
  have ht (i) (hi : into G (verts C) y i) : into G (verts C) x (jump f k i) :=
    ho.evenJump (fun _ hu => hu.1)
      (fun _ hu hv => ho.banNext (by omega) trivial hx hu hv.2)
      (Nat.le_of_eq hd) hk' (ha i hi)
  have lift {a b} (he : adj G a b) : adj R a b := by
    obtain ⟨e,he,hg⟩ := he;exact ⟨e,he,hrG _ hg⟩
  obtain ⟨i,j,hi,hj,hne⟩ := twoVerts hb
  have hne' : jump f k i≠jump f k j := fun h => hne (ho.jumpInject hi.1 hj.1 h)
  have hu : ∃ a, a∈C ∧ adj (swapIn c R e) y a ∧ adj (swapIn c R e) x (jump f k a) := by
    have h₃ (v) (hv : v∈C) : x≠v := fun h => hx (h ▸ hv)
    have h₄ (v) (hv : v∈C) : y≠v := fun h => hy (h ▸ hv)
    have h₅ := holdTwo (e:=e) hr (lift hi.2) (lift hj.2) (.inr hne) (h₄ _ hj.1)
    have h₆ := holdTwo (e:=e) hr (lift (ht i hi).2) (lift (ht j hj).2) (.inr hne') (h₃ _ (ht j hj).1)
    have h₇ := holdTwo (e:=e) hr (lift (ht i hi).2) (lift hj.2) (.inl h₁) (h₃ _ hj.1)
    have h₈ := holdTwo (e:=e) hr (lift (ht j hj).2) (lift hi.2) (.inl h₁) (h₃ _ hi.1)
    by_cases hi' : adj (swapIn c R e) y i ∧ adj (swapIn c R e) x (jump f k i)
    · exact ⟨i,hi.1,hi'⟩
    exact ⟨j,hj.1,by grind⟩
  obtain ⟨a,hu,hv,hw⟩ := hu
  obtain ⟨L,R',rfl⟩ := List.mem_iff_append.mp hu
  exact alignedSegments ho.spin (openCycle (spinCycle hc)).1
    (by simpa only [List.mem_append,or_comm] using hx)
    (by simpa only [List.mem_append,or_comm] using hy)
    (by simpa only [List.mem_append,or_comm] using hz)
    h₁ h₂ he ((List.perm_append_comm (l₁:=a::R') (l₂:=L)).length_eq.trans hl) hk hm rfl hv hw

theorem Orbit.markedEnd (h : Orbit G (allV n) C f)
    (hc : C.length=2*card (into G (verts C) x)) (hl : 4≤C.length)
    (hx : x∉C) (hi : i∈C) (hj : j∈C) (he : adj (cycleGraph C) i j) :
    adj G x i ∨ adj G x j := by
  have h' (a) (ha : a∈C) := h.coverAt (A:=into G (verts C) x) (fun _ h => h.1)
    (fun _ hv hh => h.banNext hl trivial hx hv hh.2) (Nat.le_of_eq hc) ha
  rcases h.adjacentOrientation he with ho|ho
  · rw [←ho];exact (h' i hi).imp And.right And.right
  rw [←ho];exact (h' j hj).symm.imp And.right And.right

theorem orientOpening {e g : Edge n} (hr : rep c R) (hrG : subgraph G R)
    (ho : Orbit G (allV n) C f)
    (hx : x∉C) (hs : C.length=2*card (into G (verts C) x)) (hl : 4≤C.length)
    (hg : R g) (hc : c g=c e) (he : cycleGraph C g) :
    ∃ P a, C.Perm P ∧ pathOn (swapIn c R e) (allV n) P ∧ cycleOn G (allV n) P ∧
      P.head?=some a ∧ adj G x a := by
  have h := ho.best.1
  have hc' : cycleOn (cycleGraph C) (allV n) C :=
    ⟨h.1,h.2.1,h.2.2.1,fun _ h => h⟩
  obtain ⟨P,i,j,hP,hq,h₁,h₂,he'⟩ := openAtEdge hc' he
  have hl' : 3≤P.length := hq.length_eq ▸ h.1
  have hpg : pathOn G (allV n) P :=
    ⟨hP.1,hP.2.1,hP.2.2.1,fun _ h' => h.2.2.2 _ (hP.2.2.2 _ h')⟩
  have hph : pathOn (swapIn c R e) (allV n) P := by
    refine ⟨hP.1,hP.2.1,hP.2.2.1,?_⟩
    intro a ha
    have hv := hrG _ (hpg.2.2.2 _ ha)
    exact .inr ⟨hv,fun h' => endNotAdjacent hP.2.1 hl' h₁ h₂ he'
      (repInject hr.1 hv hg (h'.trans hc.symm) ▸ ha)⟩
  have hge := h.2.2.2 _ he
  have hh := ho.markedEnd hs hl hx (hq.mem_iff.mpr (headMember h₁))
    (hq.mem_iff.mpr (List.mem_reverse.mp (headMember (List.head?_reverse.trans h₂))))
      (adjSym ⟨g,he',he⟩)
  rcases hh with hi|hj
  · exact ⟨P,i,hq,hph,kpClose hpg h₁ h₂ ⟨g,he',hge⟩ hl',h₁,hi⟩
  have hm := List.head?_reverse.trans h₂
  exact ⟨_,_,hq.trans (List.reverse_perm _).symm,pathReverse hph,
    kpClose (pathReverse hpg) hm (List.getLast?_reverse.trans h₁) (adjSym ⟨g,he',hge⟩)
      (by simpa),hm,hj⟩

theorem pairAlignment (hr : rep c R) (hrG : subgraph G R) (ho : Orbit G (allV n) C f)
    (hx : x∉C) (hy : y∉C) (hz : z∉C)
    (h₁ : x≠y) (h₂ : x≠z) (h₃ : y≠z)
    (hl : C.length=k+m) (hk : 0<k) (hm : 0<m) (hk' : k%2=0) (hm' : m%2=0)
    (hd : C.length=2*card (into G (verts C) x))
    (ha : inside (into G (verts C) y) (into G (verts C) x))
    (hf : card (into G (verts C) x) ≤ card (into G (verts C) y)+1)
    (hb : 2≤card (into G (verts C) y)) :
    HasRainbowCopy c [k+2,m+1] := by
  obtain ⟨e,he⟩ := pairExists h₃
  obtain ⟨g,hg,hu⟩ := hr.2 e
  have he' : adj (swapIn c R e) y z := ⟨e,by simp [he],.inl rfl⟩
  suffices Packs (swapIn c R e) (allV n) [k+2,m+1] from this.rainbowCopy (exchange hr e)
  have lift {a b} (he : adj G a b) : adj R a b := by
    obtain ⟨e,he,hg⟩ := he;exact ⟨e,he,hrG _ hg⟩
  by_cases hg' : cycleGraph C g
  · obtain ⟨P,a,hq,hp,hcy,hm₀,had⟩ := orientOpening hr hrG ho hx hd (by omega) hg hu hg'
    have hL := hq.length_eq
    have htop : longestCycle G (allV n) P :=
      ⟨hcy,fun Q hQ => by have := ho.best.2 _ hQ;omega⟩
    obtain ⟨r,hr'⟩ := oriented htop
    have hs := permSupport hq
    rw [hs] at ha hd hf
    exact blockedAlignment hr' hp (fun h => hx (hq.mem_iff.mpr h))
      (fun h => hy (hq.mem_iff.mpr h)) (fun h => hz (hq.mem_iff.mpr h))
      h₁ h₂ he' (by omega) hk hm hk' hm' hm₀ ⟨headMember hm₀,had⟩
      (by rwa [←hL]) ha hf (fun _ h => preserveOutside hr hg hu hg' hx (lift h))
        (fun _ h => preserveOutside hr hg hu hg' hy (lift h))
  have h := ho.best.1
  have hc : cycleOn (swapIn c R e) (allV n) C := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro a ha
    have hr' := hrG _ (h.2.2.2 a ha)
    exact .inr ⟨hr',fun h' => hg' (repInject hr.1 hr' hg (h'.trans hu.symm) ▸ ha)⟩
  exact noCycleBan hr hrG ho hc hx hy hz h₁ h₂ he' hl hk hm hk' hm' hd ha hb

end
end MixedForest
