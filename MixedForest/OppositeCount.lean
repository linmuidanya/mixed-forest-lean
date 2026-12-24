import MixedForest.FiveOffsets

/-! # Simultaneous charging at predecessor and successor pairs -/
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


theorem Orbit.noReturn (h : Orbit G S C f) (hi : i∈C)
    (hk : 1≤k) (hl : k<C.length) : jump f k i≠i := by
  obtain ⟨L,hL,hp⟩ := h.top hi
  have hm := hp.length_eq
  obtain ⟨P,Q,hq,hk'⟩ := splitAtNumber (P:=i::L) (k:=k) (by omega)
  rw [hq] at hp hL hm
  have hh : P.head?=some i := by cases P <;> simp_all only [List.length_nil,List.nil_append,
    List.head?_cons,List.cons_append,List.cons.injEq] <;> grind
  have hu : Q≠[] := by intro hu;subst Q;simp at hm;omega
  have hq' := List.head?_eq_some_head hu
  rw [←hk',hL.jumpHead hh hq']
  exact (List.nodup_append.mp hL.best.1.2.1).2.2 _ (List.mem_of_head? hh) _ (List.mem_of_head? hq') |>.symm

theorem Orbit.noCoincide (h : Orbit G S C f) (hi : i∈C) (hu : a<d) (hv : d<C.length) :
    jump f a i ≠ jump f d i := by
  rw [show d=a+(d-a) by omega,jumpAdd]
  exact (h.noReturn (h.jumpIn hi a) (k:=d-a) (by omega) (by omega)).symm

theorem pairRemoval (hA : inside A S) (hn : card A=2)
    (hg : noCross G A A) (hs : ∀ i j, A i → A j → i≠j →
      card (into G S i)+card (into G S j)≤k) :
    countIn G S ≤ countIn G (diffV S A)+k := by
  have h := pairAverage (G:=G) (cutApart S A) (by omega) (m:=k) (by
    intro i j hi hj h'
    have ha (v) : card (into G (diffV S A) v)≤card (into G S v) :=
      cardMono (fun _ h => ⟨h.1.1,h.2⟩)
    exact Nat.le_trans (Nat.add_le_add (ha i) (ha j)) (hs i j hi hj h'))
  rw [hn] at h
  rw [splitRect G hA,hg.insideZero];omega

theorem Orbit.twoDirections (h : Orbit G S C f) (hx : S x) (ho : x∉C)
    (hp : card (into G (verts C) x)=2)
    (hh : ∀ i, into G (verts C) x i → ¬adj G x (f (f i))) :
    countIn G (verts C)≤chooseTwo (C.length-4)+2*C.length := by
  obtain ⟨P,g,hg,he,hg₁,hg₂⟩ := h.back
  let A := into G (verts C) x
  let I := forward f A
  let J := forward g A
  have hv := permSupport he
  have ha : inside A (verts C) := fun _ hz => hz.1
  have ha' : inside A (verts P) := by rw [←hv];exact ha
  have hi : inside I (verts C) := h.arcIn ha
  have hj : inside J (verts C) := by rw [hv];exact hg.arcIn ha'
  have h₁ : card I=2 := (h.arcSize ha).trans hp
  have h₂ : card J=2 := (hg.arcSize ha').trans hp
  have hu : inside J (diffV (verts C) I) := by
    intro z hz
    refine ⟨hj _ hz,?_⟩
    rintro ⟨i,hi,hf⟩
    obtain ⟨j,hj,rfl⟩ := hz
    exact hh i hi (by rw [hf,hg₂ j hj.1];exact hj.2)
  have hv' : x∉P := fun h' => ho (he.mem_iff.mpr h')
  have h₃ := pairRemoval hi h₁ (h.noSuccessor hx ho) (fun _ _ => h.pairSum hx ho)
  have hJ : J=forward g (into G (verts P) x) := by unfold J A;rw [hv]
  have h₄ := pairRemoval hu h₂ (G:=G) (by rw [hJ];exact hg.noSuccessor hx hv') (k:=C.length) (by
    intro i j hi hj hh
    have ht (i) : card (into G (diffV (verts C) I) i)≤card (into G (verts P) i) := by
      rw [←hv];exact cardMono (fun _ h => ⟨h.1.1,h.2⟩)
    rw [hJ] at hi hj
    rw [he.length_eq]
    exact Nat.le_trans (Nat.add_le_add (ht i) (ht j)) (hg.pairSum hx hv' hi hj hh))
  have h₅ := partCliqueBound G (diffV (diffV (verts C) I) J)
  have := cardSubtract hi;have := cardSubtract hu;have := cardList h.best.1.2.1
  rw [show C.length-4=card (diffV (diffV (verts C) I) J) by omega]
  omega


theorem RimCase.minimumBudgets (h : RimCase c F q b η G C x f p w μ E)
    (hq : 2≤q) (hb : b≤2*q+1) : False := by
  obtain ⟨y,hy,hxy⟩ := h.second
  obtain ⟨j,hj,hg⟩ := h.attached y hy
  have H := h.toNoPairCase
  have ht (i) (hi : into G (verts C) x i) (hne : i≠j) :=
    H.oppositeOnly hq hb h.model h.orbit h.space.2.2.1 hy h.peak.2.1 hxy.symm
      (i:=j) (j:=i) ⟨hj,hg⟩ hi hne.symm
  have he : ∃ i, into G (verts C) x i ∧ i≠j := by
    obtain ⟨u,v,hu,hv,hn⟩ := twoVerts (show 2≤card (into G (verts C) x) by rw [←h.count];exact h.many)
    by_cases hi : u=j
    · exact ⟨v,hv,by grind⟩
    exact ⟨u,hu,hi⟩
  obtain ⟨u,hu,hne⟩ := he
  obtain ⟨rfl,rfl,_⟩ := ht u hu hne
  have hη : η=1 := by have := H.params;omega
  subst η
  have hl : C.length=14 := h.length
  have hc : j∈C := hj
  have hh (i) (hi : into G (verts C) x i) : i=j ∨ i=jump f 7 j :=
    or_iff_not_imp_left.mpr (fun h' => (ht i hi h').2.2.symm)
  have hp : p=2 := by
    have h₀ : inside (into G (verts C) x) (verts [j,jump f 7 j]) :=
      fun i hi => by simpa [verts] using hh i hi
    have h₁ := cardMono h₀
    rw [cardList (by simp [Ne.symm (h.orbit.noReturn hc (k:=7) (by decide) (by omega))]),
      ←h.count] at h₁
    have := h.many
    simp at h₁;omega
  subst p
  have hm := h.orbit.twoDirections (x:=x) trivial h.peak.2.1 h.count.symm (by
    intro i hi h'
    have hn := hh (f (f i)) ⟨h.orbit.step (h.orbit.step hi.1),h'⟩
    rcases hh i hi with rfl|rfl
    · rcases hn with hn|hn
      · exact h.orbit.noReturn hc (k:=2) (by decide) (by omega) hn
      · exact h.orbit.noCoincide hc (a:=2) (d:=7) (by decide) (by omega) hn
    · change jump f 2 (jump f 7 j)=j ∨ jump f 2 (jump f 7 j)=jump f 7 j at hn
      rw [←jumpAdd] at hn
      rcases hn with hn|hn
      · exact h.orbit.noReturn hc (k:=9) (by decide) (by omega) hn
      · exact h.orbit.noCoincide hc (a:=7) (d:=9) (by decide) (by omega) hn.symm)
  have hw := h.firstLine
  have hμ := missingEq G (verts C)
  rw [hl,show chooseTwo (14-4)=45 by decide] at hm
  rw [←h.loss,h.space.2.2.2,show chooseTwo 14=91 by decide] at hμ
  rw [show rimWidth 2 5 1=70 by decide] at hw
  have := h.account.1;have := h.max
  omega

theorem RimCase.twoUp (h : RimCase c F q b η G C x f p w μ E) (hq : 2≤q) :
    False := by
  by_cases hb : 2*q+2≤b
  · exact h.beyondFirstTwo hq hb
  · exact h.minimumBudgets hq (by omega)

end
end MixedForest
