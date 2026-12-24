import MixedForest.TerminalOrder

/-! # Restoring the full representative while keeping an induced high set -/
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


variable {H₀ : Graph m} {Z₀ : VSet m} {φ : Fin m → Fin n}

def spreadSet (φ : Fin m → Fin n) (Z : VSet m) : VSet n :=
  fun x => ∃ y,Z y ∧ φ y=x

theorem spreadSize (hφ : ∀ i j,φ i=φ j → i=j) (Z : VSet m) :
    card (spreadSet φ Z)=card Z := by
  have hi : spreadSet φ Z=verts ((vertices Z).map φ) := by
    funext i
    apply propext
    simp [spreadSet,verts,vertexMem]
  rw [hi,cardList (mappedDistinct (distinctVertices _) (fun i _ j _ => hφ i j)),List.length_map];rfl

def spreadGraph (φ : Fin m → Fin n) (H : Graph m) : Graph n :=
  fun e => ∃ a,H a ∧ e∈edgeBetween (φ a.val.1) (φ a.val.2)

theorem spreadRep (hr : rep (pullColor c φ) H₀) (hφ : ∀ i j,φ i=φ j → i=j) :
    ∃ R,rep c R ∧ ∀ i j,adj H₀ i j → adj R (φ i) (φ j) := by
  have h : rainbow c (spreadGraph φ H₀) := by
    apply rainbowOf
    rintro e f ⟨a,ha,he⟩ ⟨b,hb,hf⟩ heq
    rw [eqCol c he,eqCol c hf] at heq
    have hab := repInject hr.1 ha hb heq
    subst b
    obtain ⟨t,ht⟩ := pairExists (show φ a.val.1≠φ a.val.2 from fun he => by have := a.property;have := hφ _ _ he;omega)
    rw [ht,List.mem_singleton] at he hf;exact he.trans hf.symm
  obtain ⟨R,hR,hs⟩ := extendRainbow h
  refine ⟨_,hR,?_⟩
  intro i j he
  obtain ⟨t,ht⟩ := pairExists (show φ i≠φ j from fun h => adjNe he (hφ _ _ h))
  have hv : t∈edgeBetween (φ i) (φ j) := by simp [ht]
  obtain ⟨a,he,ha⟩ := he
  refine ⟨t,hv,hs _ ⟨a,ha,?_⟩⟩
  rcases pairVertices he with ⟨hi,hj⟩|⟨hj,hi⟩
  · rwa [hi,hj]
  rwa [hi,hj,betweenSym]

theorem spreadReturn (hr : rep (pullColor c φ) H₀) (hφ : ∀ i j,φ i=φ j → i=j)
    (hS : ∀ i,Z₀ i → d≤degreeIn H₀ Z₀ i) :
    ∃ R S,rep c R ∧ card S=card Z₀ ∧ ∀ x,S x → d≤degreeIn R S x := by
  obtain ⟨R,hR,ht⟩ := spreadRep hr hφ
  refine ⟨R,spreadSet φ Z₀,hR,spreadSize hφ _,?_⟩
  rintro x ⟨i,hi,rfl⟩
  apply Nat.le_trans (hS _ hi)
  unfold degreeIn deg
  rw [←spreadSize hφ (neighbors (induced H₀ Z₀) i)]
  apply cardMono
  rintro a ⟨j,hj,rfl⟩
  have he := indAdj.mp hj
  exact indAdj.mpr ⟨ht _ _ he.1,⟨i,hi,rfl⟩,j,he.2.2,rfl⟩


theorem NearRegular.aboveWidth {d : Nat} (h : NearRegular G d S T B)
    (hh : F.sum-3+card T ≤ card S) (hr : rep c G) (h2 : 2∈F)
    (hu : 2*d≤F.sum) (hu' : F.sum≤2*d+1) (hd : 6≤d) (hn : F.sum<n)
    (hshort : card S≠F.sum-3) :
    HasRainbowCopy c F := by
  by_cases he : 2*d+1 ≤ card S
  · obtain ⟨R,hR,hp⟩ : ∃ R, rep c R ∧ hasPath R (allV n) (2*d+1) := by
      obtain ⟨x,hx⟩ := cardPos (S:=S) (by omega)
      obtain ⟨A,hA,hx'⟩ := componentAt G hx
      by_cases hr' : 2*d+1 ≤ card A
      · refine ⟨G,hr,longComponentOdd (T:=B) hA.2.1 hr' ?_ ?_⟩
        · intro v hv _
          rw [componentDegree hA hv]
          have := h.floor _ (hA.1 _ hv);have := h.small;omega
        intro v hv ha
        rw [componentDegree hA hv]
        exact ⟨h.mild _ (hA.1 _ hv) ha,h.total _ (hA.1 _ hv)⟩
      obtain ⟨y,hy,hny⟩ := cardPos (S:=diffV S A) (by have := cardSubtract hA.1;omega)
      obtain ⟨C,hC,hy'⟩ := componentAt G hy
      exact h.join (by omega) hr hA hC (EvenForest.CycleBound.separate hA hC hy' hny)
    exact (Packs.fromLong hp (by omega) hu').rainbowCopy hR
  have hl : card T≤3 := by omega
  by_cases hF : F.sum ≤ card S
  · obtain ⟨P,hp,he⟩ := h.trace hr hd (by omega) (by omega) hl 0
    have h' : pathOn G S P := pathLift hp (fun _ h => h.1)
    exact (Packs.fromLong ⟨P,h',he⟩ (by omega) hF).rainbowCopy hr
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=outside S) (by have := cardOutside S;omega)
  obtain ⟨R,hR,hA,hB⟩ := prescribe hr (L:=[(u,v)]) (by simp [hne]) (by simp)
  have hi : inside S (free u v) := by intro v hv';unfold free;unfold outside at hu hv;grind
  obtain ⟨P,hp,he⟩ := h.trace hr hd (by omega) (by omega) hl (shade c (u,v))
  exact pathAndPair hR (hA (u,v) (by simp)) h2
    (pathLengthDown (pathWiden (pathLift hp hB) hi) (k:=F.sum-2) (by omega) (by omega)) (by omega)

theorem NearRegular.clipped {T B : VSet m} (h : NearRegular H₀ d Z₀ T B)
    (hh : F.sum-3+card T ≤ card Z₀) (hr : rep (pullColor c φ) H₀) (h2 : 2∈F)
    (hu : 2*d≤F.sum) (hu' : F.sum≤2*d+1) (hd : 6≤d) (hn : F.sum<m) (hm : m≤n)
    (hk : chooseTwo (F.sum-3)+2 ≤ UsesColors c) (hφ : ∀ i j,φ i=φ j → i=j) :
    HasRainbowCopy c F := by
  by_cases hs : card Z₀=F.sum-3
  · obtain ⟨R,S,hR,he,ht⟩ := spreadReturn (Z₀:=Z₀) (d:=d) hr hφ
      (fun i hi => h.regular i hi (fun ht => by have := removeOneCard ht;omega))
    exact oneShortReserve hR h2 (by omega : card S+3=F.sum) (by omega)
      (by rwa [he,hs]) (by omega) (by omega) (by omega) ht
  exact (pullCopy hφ (S:=allV n) (fun _ => trivial)
    (h.aboveWidth hh hr h2 hu hu' hd hn hs)).forget

end
end MixedForest
