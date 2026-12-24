import MixedForest.FoldExposed

/-! # The exact loss when a canonical odd component is removed -/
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

theorem foldLinear (h : a≤m) (hn : n=m+2*t+2) :
    splitValue m a+(splitValue n t+a*(t+2))=splitValue n (a+t) := by
  have := splitExact h
  have := splitExact (b:=t) (n:=n) (by omega)
  have := splitExact (b:=a+t) (n:=n) (by omega)
  have := twiceChoose (a+1);have := twiceChoose (t+1);have := twiceChoose (a+t+1)
  grind

/-- Cross-multiplication avoids choosing either real crossover or rounding.
Here b is the old budget and a is the new one. -/
theorem foldCliqueSlack {k' : Nat} (ha : q≤a+1) (hb : a+t=b) (hn : n=m+2*t+2)
    (hh : 1≤t) (hk : k=2*b+q+1) (hk' : k'=2*a+q) (hm : a≤m) :
    a*chooseTwo k' + a*(splitValue n t+a*(t+2)) ≤ a*chooseTwo k ∨
      chooseTwo k' ≤ splitValue m a := by
  have hz : t*q*(q+1)≤a*t*b+2*b*q := by
    have hy := Nat.mul_le_mul_left q (show q+1≤a+2 by omega)
    have h₁ := Nat.mul_le_mul_left t hy
    have h₂ := Nat.mul_le_mul_left (t*a) (show q≤b by omega)
    have h₃ := Nat.mul_le_mul_right q (show t≤b by omega)
    grind
  have h₀ : b*chooseTwo k'+a*splitValue n b ≤ a*chooseTwo k+b*splitValue m a := by
    have h₁ := congrArg (a * ·) (splitExact (b:=b) (n:=n) (by omega))
    have h₂ := congrArg (b * ·) (splitExact hm)
    have h₃ := congrArg (a * ·) (twiceChoose (b+1))
    have h₄ := congrArg (b * ·) (twiceChoose (a+1))
    have h₅ := congrArg (a * ·) (twiceChoose k)
    have h₆ := congrArg (b * ·) (twiceChoose k')
    subst k k' b n
    clear hm hh ha
    grind (ringSteps := 450000)
  by_cases h : chooseTwo k' ≤ splitValue m a
  · exact .inr h
  left
  have h₁ := Nat.mul_le_mul_left t (Nat.le_of_not_ge h)
  rw [←hb,←foldLinear hm hn,Nat.add_mul,Nat.add_mul, Nat.mul_add a (splitValue m a)] at h₀
  omega

theorem foldPrice (h : F.Perm ((2*t+1)::J)) (h2 : 2∈J)
    (ht : 1≤t) (hn : F.sum+2≤n) (hm : m+2*t+2=n)
    (hp : 1≤oddCount J) (hr : oddCount J≤a) (ha : matchingBudget J=a+2) :
    mixedValue m J+(splitValue n t+a*(t+2))≤mixedValue n F := by
  obtain ⟨hb,hq,he⟩ := perm_parameters h
  have hs := perm_total h
  rw [matchingBudget] at hb
  rw [evenCount] at he
  rw [oddCount] at hq
  rw [List.sum_cons] at hs
  have hh := sum_eq_twice_budget_add_oddCount J
  have h₁ := sum_eq_twice_budget_add_oddCount F
  have h₂ : F.contains 2=true := List.contains_iff_mem.mpr (h.mem_iff.mpr (by simp [h2]))
  have hx : evenCount F=evenCount J := by omega
  have hy : matchingBudget F-2=a+t := by omega
  have hz := foldCliqueSlack (q:=oddCount F) (m:=m) (a:=a) (b:=a+t) (by omega)
    rfl hm.symm ht (k:=F.sum-3) (k':=J.sum-3) (by omega) (by omega) (by omega)
  have h₀ : chooseTwo (J.sum-3)+(splitValue n t+a*(t+2))≤chooseTwo (F.sum-3) ∨
      chooseTwo (J.sum-3) ≤ splitValue m a := by
    have : 0<a := by omega
    rw [←Nat.mul_add] at hz
    exact hz.imp (Nat.le_of_mul_le_mul_left · this) id
  rw [mixedValue_general (.inr (by omega : J.sum<m)),mixedValue_general (.inr (by omega : F.sum<n)),
    h₂,show J.contains 2=true by simp [h2],hy,ha,Nat.add_sub_cancel,hx,
    ite_eq_left rfl, Nat.sub_sub,Nat.sub_sub,show 2+1=(3:Nat) by rfl, ← foldLinear (a:=a) (by omega) hm.symm]
  omega


theorem peelForbiddenAt (h : SingleFold c G W A B a J)
    (h₁ : 2≤a ∨ 0<evenCount J)
    (hj : ∀ i∈J,2≤i) (he : 3≤card W)
    (hc : mixedValue n (2::(2*a+1)::J)<UsesColors c)
    (hr : ∀ {m F}, m<n → 2∈F → oddCount F=oddCount J → IsMixed F → F.sum≤m → antiRamsey m F=mixedValue m F) :
    ¬Removable G W B J := by
  rintro ⟨t,T,F,P,U,x,y,ht,hp,hi,hT,hx,hy,hF⟩
  let F₀ := 2::(2*a+1)::F
  have ha := h.positive
  have hm : ∀ i∈F,2≤i := fun i h => hj _ (hp.mem_iff.mpr (by simp [h]))
  have hf : IsMixed F₀ := by
    refine ⟨?_,⟨2*a+1,by simp [F₀],by omega⟩,⟨2,by simp [F₀],by decide⟩⟩
    intro i hh;rcases List.mem_cons.mp hh with rfl|hi
    · omega
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact hm _ hi
  have hπ : (2::(2*a+1)::J).Perm ((2*t+1)::F₀) :=
    ((hp.cons _).cons _).trans (((List.Perm.swap ..).cons _).trans (.swap ..))
  let m := card (outside (plusRoot T x))
  have hT' := (Tiles.ofPath hF.track).2
  rw [hF.spans] at hT'
  simp [hF.length] at hT'
  have hh : m+2*t+2=n := by
    have := cardOutside (plusRoot T x)
    rw [rootedCard hF.offx] at this
    unfold m;omega
  have hn := h.sizes.1
  rw [perm_total hp,List.sum_cons] at hn
  have hs : F₀.sum<m := by simp [F₀];omega
  have htq := (perm_parameters hp).2.1
  rw [oddCount] at htq
  have hv := hr (F:=F₀) (show m<n by omega) (by simp [F₀])
    (by unfold F₀;rw [oddCount,oddCount];omega) hf (by omega)
  have hb := (matchedOrders hm).1
  have := count_components F
  have hz := (perm_parameters hp).2.2
  rw [evenCount] at hz
  have h₀ := h.cutCost hp hi hT hx hy hF hm ht
  have h' := foldPrice (a:=a-1+matchingBudget F) hπ (by simp [F₀]) ht
    (by simp [perm_total hp];omega) hh (count_odd_pos.mpr hf.2.1)
    (by unfold F₀;rw [oddCount,oddCount];omega)
    (by unfold F₀;rw [matchingBudget,matchingBudget];omega)
  have hr' := hF.restore (J:=F₀) (S:=plusRoot T x) h.full.1 rfl
    (by change antiRamsey m F₀ < _;rw [hv];omega)
  exact h.no (rainbowContain (perm_contained hπ) hr')

theorem peelForbidden (h : SingleFold c G W A B a J)
    (h₁ : 2≤a ∨ 0<evenCount J)
    (hj : ∀ i∈J,2≤i) (he : 3≤card W)
    (hc : mixedValue n (2::(2*a+1)::J)<UsesColors c)
    (hr : ∀ {m F}, m<n → IsMixed F → F.sum≤m → antiRamsey m F=mixedValue m F) :
    ¬Removable G W B J :=
  peelForbiddenAt h h₁ hj he hc (fun h _ _ => hr h)

end
end MixedForest
