import MixedForest.CoreAccount

/-! # Opening a path through all but at most one vertex of the last component -/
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


theorem lastIndexCost (hk : 24≤k) (ht : 2≤t) (hh : 2*t<k) :
    33*(k-1)+20*(chooseTwo (k-t)+t*t) < 20*chooseTwo k := by
  have hl : 132*(k-1)+20*4+30*4*4 < 40*k*4 := by omega
  have hu : 132*(k-1)+20*(k-1)+30*(k-1)*(k-1)<40*k*(k-1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 24+i-1=23+i by omega];grind
  have h := minimumEnds (show 4≤2*t by omega) (show 2*t≤k-1 by omega) hl hu
  have := twiceChoose (k-t)
  have := twiceChoose k
  have hv : k-t+t=k := by omega
  have ha : 2*(k*t)+2*chooseTwo (k-t)=t*t+2*chooseTwo k+t := by grind
  have hb : 40*k*(2*t)=80*(k*t) := by grind
  have hc : 30*(2*t)*(2*t)=120*(t*t) := by grind
  omega

theorem lastRootPath (hk : card S=k) (hs : 24≤k)
    (hr : S x) (hd : 2≤degreeIn G S x)
    (hp : 20*chooseTwo k < 20*countIn G S + 33*(k-1)) :
    ∃ P, pathOn G S P ∧ P.head?=some x ∧ k≤P.length+1 := by
  by_cases hc : hasCycle G S (card S)
  · obtain ⟨P,hp,he,hk'⟩ := pathOrder hc hr (by omega : 1≤card S) (Nat.le_refl _)
    exact ⟨_,hp,he,by omega⟩
  obtain ⟨t,A,ht,hA,h₀,ha,hD⟩ := cycleObstruction (by omega) hc
  by_cases he : 2≤t
  · obtain ⟨T,ht',hl⟩ := smallerSet hA
    have hi : inside T S := fun i h => ha _ (ht' i h)
    have hL := lowCharge hi (fun i h => hD _ (ht' i h))
    have he' := countCap G (diffV S T)
    have hs' := cardSubtract hi
    rw [show card (diffV S T)=k-t by omega] at he'
    have := lastIndexCost hs he (by omega)
    rw [hl] at hL
    omega
  obtain ⟨i,hi⟩ := cardPos h₀
  have hu := hD _ hi
  have hi' : without S i x := ⟨hr,fun h => by subst i;omega⟩
  have hl := removeOneCard (ha i hi)
  have hm := eraseCount G S i
  have hv : chooseTwo (card (without S i))+card (without S i)=chooseTwo k := by
    have h : k=card (without S i)+1 := by omega
    rw [h]
    have := twiceChoose (card (without S i))
    have := twiceChoose (card (without S i)+1)
    grind
  obtain ⟨P,hP,ha,hL⟩ := denseStart (G:=G) hi' (by omega) (by omega)
  exact ⟨P,pathWiden hP (fun _ h => h.1),ha,by omega⟩

end
end MixedForest
