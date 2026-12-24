import MixedForest.ClipHigh

/-! # Two small matching budgets at the third odd component -/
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


theorem trimPalette (hr : rep c G) (hL : ∀ i, L i → deg G i ≤ r) (hl : k≤card L) :
    ∃ m, m+k=n ∧ ∃ φ : Fin m → Fin n, (∀ i j, φ i=φ j → i=j) ∧
      UsesColors c≤UsesColors (pullColor c φ)+k*r := by
  obtain ⟨A,hi,ha⟩ := smallerSet hl
  let S := diffV (allV n) A
  have hh := cardSubtract (show inside A (allV n) from fun _ _ => trivial)
  rw [ha,cardAll] at hh
  let φ : Fin (card S) → Fin n := (vertices S).get
  have hφ : ∀ x y, φ x = φ y → x = y :=
    fun _ _ h => Fin.ext ((distinctVertices S).getElem_inj.mp h)
  have ho : ∀ x, S x → ∃ a, φ a = x :=
    fun _ hx => List.mem_iff_get.mp (vertexMem.mpr hx)
  have hP := pullPalette c ho
  have hx := rainbowBound hr.1 S
  have he := eraseMany (G:=G) (S:=allV n) (A:=A) (d:=r) (fun _ _ => trivial)
    (fun i h => Nat.le_trans (show degreeIn G (allV n) i ≤ deg G i from
      cardMono (fun _ hj => (indAdj.mp hj).1)) (hL i (hi i h)))
  rw [countAllEdges,repSize hr,ha] at he
  exact ⟨card S,by unfold S;omega,φ,hφ,by unfold S at *;omega⟩

theorem clipPrices (hb : b=3 ∨ b=4) (hk : k=2*b+4) (hm : m=k+5)
    (hn : b=3 ∧ (n=16 ∨ n=17) ∨ b=4 ∧ n=19) (hη : η≤1)
    (hc : chooseTwo k+2≤K₀) (hx : splitValue n b+2+η≤K₀)
    (hl : K₀≤D+(n-m)*(b-2)) :
    chooseTwo (k-1)+9≤D ∧ chooseTwo (k-1)+(b+3)+2≤D ∧
    chooseTwo (k-3)+3+m≤D ∧ splitValue (m-1) (b-1)+1+η+m≤D ∧
    chooseTwo (k-3)+1+(k+2*(b+3))+1≤D ∧
    splitValue (m-3) (b-1)+1+η+(k+2*(b+3))+1≤D := by
  subst k m
  rcases hn with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    simp [splitValue,chooseTwo] at * <;> omega

theorem clippedRestore {φ : Fin m → Fin n}
    (h₂ : 2∈J) (hF : F.Perm (3::J))
    (hh : ∀ t, J.sum≤t → t<n → antiRamsey t J=mixedValue t J)
    (hb : b=3 ∨ b=4) (hk : J.sum=2*b+4) (hb' : matchingBudget J=b+1)
    (hn : b=3 ∧ (n=16 ∨ n=17) ∨ b=4 ∧ n=19) (hm : m=J.sum+5)
    (hc : mixedValue n F<UsesColors c) (hφ : ∀ i j,φ i=φ j → i=j)
    (hl : UsesColors c ≤ UsesColors (pullColor c φ)+(n-m)*(b-2))
    (hno : ¬HasRainbowCopy c F) : False := by
  rw [perm_value hF] at hc
  obtain ⟨hc',hx⟩ := pairValueCost h₂ hb' hc (by omega)
  obtain ⟨h₀,h₁,h₂',h₃,h₄,h₅⟩ := clipPrices hb hk hm hn
    (show bonus J≤1 by unfold bonus;split <;> omega) hc' hx hl
  have hm' : ∀ i, J.sum ≤ i → i ≤ m-1 → antiRamsey i J + m ≤ UsesColors (pullColor c φ) := by
    intro i hi ht
    rw [hh i hi (by omega)]
    by_cases he : i=J.sum
    · rw [he,mixedValue_spanning h₂];split <;> omega
    have := otherValueCost (n:=i) h₂ hb' (by omega)
    have := splitAdvance (m:=i) (n:=m-1) (b:=b-1) (by omega) ht
    omega
  have ht : Trial (pullColor c φ) J (J.sum+3) (J.sum+2*(b+3)) := by
    refine ⟨rfl,by omega,fun hp => hno (rainbowContain (perm_contained hF)
      (pullCopy hφ (S:=allV n) (fun _ => trivial) hp).forget),hm' _ (by omega) (by omega),?_⟩
    rw [hh _ (by omega) (by omega)]
    have := otherValueCost (n:=m-3) h₂ hb' (by omega)
    omega
  exact hno (rainbowContain (perm_contained hF) (clippedTrial hφ ht h₂ (by omega : 6≤b+3)
    (by omega) hm (by omega) hm' h₀ h₁ hc'))
end
end MixedForest
