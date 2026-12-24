import MixedForest.DegreeCycle

/-! # Extending the high set by one or two genuine host edges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {N d q b η D K₀ ξ L₀ a r : Nat}


theorem firstStep (hr : rep c G) (hs : 3 ≤ card S) (h0 : card S < n)
    (hm : ∀ x, S x → d ≤ degreeIn G S x) (hd : 5 ≤ d)
    (hu : card S ≤ 2*d) (h5 : d=5 → card S < 2*d) :
    ∃ R, rep c R ∧ hasPath R (allV n) (card S+1) := by
  obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
  obtain ⟨y,hy⟩ := cardPos (S:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(y,x)]) (by simp;grind [outside]) (by simp)
  have hv := degreeBlocked (L:=[(y,x)].map (shade c)) hr.1 hs hm (by simp) hd hu
    (by simp;omega) (by intro; simp;omega)
  obtain ⟨P,hP,heq,hl⟩ := pathOrder hv hx (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hsub) (T:=allV n) (fun _ _ => trivial))
    heq (ha (y,x) (by simp)) trivial (fun h => hy (hP.2.2.1 _ h))
  exact ⟨_,hR,_,hp,by simp [hl]⟩

theorem secondStep (hr : rep c G) (hs : 3 ≤ card S) (h0 : card S+2 ≤ n)
    (hk : chooseTwo (card S)+2 ≤ UsesColors c)
    (hm : ∀ x, S x → d ≤ degreeIn G S x) (hd : 5 ≤ d)
    (hu : card S < 2*d) (h5 : d=5 → card S+2 ≤ 2*d) :
    ∃ R, rep c R ∧ hasPath R (allV n) (card S+2) := by
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,_⟩ :=
    incidentChoice (S:=S) (c:=c) h0 (by omega) hk
  have hxy := adjNe (show adj (complete n) x y from ⟨e,he,trivial⟩)
  rw [eqCol c he,eqCol c hf] at hne
  obtain ⟨R,hR,ha,hsub⟩ := prescribe hr (L:=[(x,y),(y,z)])
    (by simp [hxy];grind) (by simp [shade,hne])
  have hv := degreeBlocked (L:=[(x,y),(y,z)].map (shade c)) hr.1 hs hm (by simp) hd
    (by omega) (by simp;omega) (by intro; simp;omega)
  obtain ⟨P,hP,heq,hl⟩ := pathOrder hv hz (l:=card S) (by omega) (by omega)
  have hp := pathPrepend (pathWiden (pathLift hP hsub) (T:=allV n) (fun _ _ => trivial))
    heq (ha (y,z) (by simp)) trivial (fun h => hy (hP.2.2.1 _ h))
  have hp' := pathPrepend hp (show (y::P).head?=some y from rfl) (ha (x,y) (by simp)) trivial
    (by simp [hxy,show x∉P from fun h => hx (hP.2.2.1 _ h)])
  exact ⟨_,hR,_,hp',by simp [hl]⟩

theorem externalNeighbor (hx : S x) (he : degreeIn G S x < deg G x) :
    ∃ v, ¬S v ∧ adj G x v := by
  have hp := upperDegreeSplit G (S:=outside S) (a:=x) (fun h => h hx)
  rw [outsideOutside] at hp
  obtain ⟨v,hv⟩ := cardPos (S:=into G (outside S) x) (by omega)
  exact ⟨v,hv⟩

theorem High.large (hs : High G N d S T) (hr : rep c G) (h : Trial c J N D)
    (hk : chooseTwo (N-2)+2 ≤ UsesColors c) (hd : RestoreData N d q b η) :
    N ≤ card S := by
  have ⟨h1,h2,h3,_,_,_,h5,_⟩ := hd.range
  have hh := h.host
  have hc := hs.many
  apply Nat.le_of_not_gt
  intro hl
  by_cases hex : ∀ x, S x → d ≤ degreeIn G S x
  · by_cases hu : card S+1=N
    · obtain ⟨R,hR,hp⟩ := firstStep hr (by omega) (by omega) hex h1 (by omega)
        (by intro;omega)
      rw [hu] at hp
      exact h.noPath hR hp
    have he : card S=N-2 := by omega
    obtain ⟨R,hR,hp⟩ := secondStep hr (by omega) (by omega) (by rw [he];exact hk) hex h1
      (by omega) (by intro;omega)
    rw [show card S+2=N by omega] at hp
    exact h.noPath hR hp
  obtain ⟨x,hx,hdeg⟩ : ∃ x, S x ∧ degreeIn G S x < d :=
    Classical.byContradiction fun hn => hex fun x hx => Nat.le_of_not_gt fun ha => hn ⟨x,hx,ha⟩
  have ht : T x := Classical.byContradiction fun ha => Nat.not_le_of_gt hdeg (hs.regular x hx ha)
  have := removeOneCard ht
  obtain ⟨P,hP,hhd,hln⟩ := oneRooted (S:=S) (d:=d) (by omega) (by omega)
    hx (by have := hs.except _ ht;omega)
    (fun y hy hn => hs.regular _ hy (fun h' => hn (equalSingle h' ht (by omega))))
  obtain ⟨y,hy,ha⟩ := externalNeighbor hx (by rw [hs.finalDeg _ ht];exact hdeg)
  have hp := pathPrepend (pathWiden hP (T:=allV n) (fun _ _ => trivial))
    hhd (adjSym ha) trivial (fun h => hy (hP.2.2.1 _ h))
  exact h.noPath hr ⟨_,hp,by simp;omega⟩

end
end MixedForest
