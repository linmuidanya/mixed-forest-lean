import MixedForest.Survive

/-! # The retained set must fit inside the target clique -/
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


variable {s : Nat}

theorem pathAfterBanIndex (hr : rainbow c G) (hc : 3≤card S)
    (hd : ∀ z, S z → d≤degreeIn G S z) (hh : 4≤d) (i : Nat)
    (hn : ¬hasPath (EvenForest.discard c G [i]) S (card S)) :
    ∃ j, d+1≤j ∧ 2*j≤card S ∧
      countIn (EvenForest.discard c G [i]) S≤chooseTwo (card S-j)+j*(j-1) := by
  obtain ⟨j,A,_,hj,hj',ha,hl,ht,_⟩ := smallSets hc hn
  have hs : d≤j := by
    obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
    have := degreeBanIn hr x S [i];simp at this
    have := hd x (ha _ hx);have := ht x hx;omega
  have hR := lowCharge ha ht
  have hu : d+1≤j := by
    have hG := minCharge ha (k:=d) (fun x hx => hd x (ha x hx))
    have he := monoCount (H:=G) (G:=EvenForest.discard c G [i]) (fun _ h => h.1) (diffV S A)
    have hS := discardLoss hr S [i]
    have hB := discardLoss hr A [i]
    simp at hS hB
    apply Nat.le_of_not_gt;intro h
    have hz : d=j-1+1 := by omega
    rw [hz,Nat.add_mul,Nat.one_mul] at hG;omega
  refine ⟨j,hu,hj',?_⟩
  have hc := countCap (EvenForest.discard c G [i]) (diffV S A)
  have := cardSubtract ha
  rw [show card S-j=card (diffV S A) by omega, Nat.mul_comm j]
  rw [hl] at hR;omega

theorem largeCorePath (hr : rainbow c G) (hs : 10≤s) (hd : ∀ z, U z → s+1≤degreeIn G U z)
    (hh : 2*s+1≤k) (hk : k≤2*s+2) (hu : card U≤k+2)
    (hc : splitValue (card U) s+6<countIn G U) (ht : k<card U)
    (i : Nat) : ∃ m, k+1≤m ∧ hasPath (EvenForest.discard c G [i]) U m := by
  let H := EvenForest.discard c G [i]
  by_cases hp : hasPath H U (card U)
  · exact ⟨_,ht,hp⟩
  obtain ⟨j,hl,hj,_⟩ := pathAfterBanIndex hr (by omega) hd (by omega) i hp
  have hsize : card U=2*s+4 := by omega
  obtain ⟨y,hy,hy'⟩ : ∃ y, U y ∧ degreeIn H U y≤s+1 := by
    obtain ⟨j,y,hy,_,he,hf,_⟩ := pathIndex (by omega) hp
    exact ⟨_,hy,by omega⟩
  have hv := removeOneCard hy
  have ht : ∀ z, without U y z → s≤degreeIn G (without U y) z := by
    intro z hz
    have h₀ := eraseDegree G hy hz.1 hz.2
    have := hd z hz.1
    split at h₀ <;> omega
  by_cases hp' : hasPath H (without U y) (card (without U y))
  · obtain ⟨P,hp',he⟩ := hp'
    exact ⟨_,show k+1≤card (without U y) by omega,_,pathWiden hp' (fun _ h => h.1),he⟩
  obtain ⟨a,ha,ha',he⟩ := pathAfterBanIndex hr (by omega) ht (by omega) i hp'
  have hz : a=s+1 := by omega
  have h₁ := discardLoss hr U [i];simp at h₁
  have h₂ := eraseCount H U y
  change countIn H (without U y)≤_ at he
  change countIn G U ≤ countIn H U+1 at h₁
  have h₃ := splitExact (show s≤card U by omega)
  rw [show card (without U y)-a=s+2 by omega,show a-1=s by omega,hz] at he
  have := twiceChoose (s+2)
  have := twiceChoose (s+1)
  rw [hsize] at h₃
  grind


theorem retainedSize (hr : rep c G) (hs : 10≤s)
    (hd : ∀ z, U z → s+1≤degreeIn G U z)
    (hh : 2*s+1≤k) (hk : k≤2*s+2) (hu : card U≤k+2)
    (hc : splitValue (card U) s+6<countIn G U)
    (h₂ : 2∈F) (hn : F.sum=k+3) (hf : F.sum<n)
    (ha : ¬HasRainbowCopy c F) : card U≤k := by
  apply Nat.le_of_not_gt;intro ht
  have := cardOutside U
  obtain ⟨u,v,hu,hv,hne⟩ := twoVerts (A:=outside U) (by omega)
  obtain ⟨m,hm,P,hP,hL⟩ := largeCorePath hr.1 hs hd hh hk (by omega) hc ht (col c u v)
  obtain ⟨R,hR,h₁,h₂'⟩ := prescribe hr (L:=[(u,v)]) (by simpa) (by simp)
  have hab : adj R u v := h₁ (u,v) (by simp)
  have hp : pathOn R U P := pathLift hP h₂'
  have hπ := List.perm_cons_erase h₂
  have ht := perm_total hπ
  rw [List.sum_cons] at ht
  have hU : inside U (free u v) :=
    fun i hi => ⟨fun h => hu (h ▸ hi),fun h => hv (h ▸ hi)⟩
  exact ha (packWithReserve hR hab hπ
    (Packs.fromLong ⟨_,pathWiden hp hU,hL⟩ (by omega) (by omega)))

/-- All quantities in the choice of the reserve are taken from the
same full representative. -/
structure Kept (c : Coloring n) (F : List Nat) (q b η k s w : Nat)
    (G : Graph n) (U W : VSet n) : Prop where
  mixed : IsMixed F
  pair : 2∈F
  order : F.sum=k+3
  many : 5≤q
  budget : 2*q≤b+1
  flag : η≤1
  index : k=2*b+q+1
  level : s=b+q/2
  wide : 5≤w
  width : n=k+w+2
  early : splitValue (n-1) b+η<chooseTwo k
  first : chooseTwo k+2≤UsesColors c
  second : splitValue n b+2+η≤UsesColors c
  avoids : ¬HasRainbowCopy c F
  full : rep c G
  lower : s+retainP q ≤ card U
  upper : card U≤k
  minD : ∀ z,U z → s+1≤degreeIn G U z
  excess : splitValue (card U) s+chooseTwo (retainP q-1)<countIn G U
  off : apart W U
  rows : card W=w
  null : noCross G W W
  paid : contacts G W (outside W) ≤ (b+1-q)*w+3*(q-1)

theorem Critical.kept (h : Critical F n) (h₂ : 2∈F) :
    ∃ c : Coloring n, ∃ q b η k s w G U W, Kept c F q b η k s w G U W := by
  obtain ⟨hq,h₃,_⟩ := h.foldedCore h₂
  obtain ⟨c,hno,hc⟩ := h.exampleColor
  obtain ⟨G,_,_,_,a,J,h₀⟩ := h.fold h₂ (by omega) hc hno
  obtain ⟨W,A,B,hf,hA,hB⟩ := h₀.optimized
  generalize he : oddCount F=q at *
  let η := soleExtra F
  have hη : soleExtra F=η := rfl
  let b := matchingBudget F-2
  have hq' := longBudget h.mixed.1 h₃
  rw [he] at hq'
  have hv := count_even_pos.mpr h.mixed.2.2
  have hb : matchingBudget F=b+2 := by unfold b;omega
  have hh : 2*q≤b+1 := by omega
  have hη' : soleExtra F≤1 := by unfold soleExtra;split <;> omega
  have hη₀ : b+1=2*q → soleExtra F=1 :=
    fun _ => by unfold soleExtra;rw [ite_eq_left (by omega : evenCount F=1)]
  have ht : 2≤a := by
    have h₁ := hf.positive
    have h₄ : 2*a+1≠3 := by
      intro he
      exact h₃ (hf.order.mem_iff.mpr (by simp [he]))
    omega
  let k := 2*b+q+1
  let s := b+q/2
  have hN := sum_eq_twice_budget_add_oddCount F
  have hk : F.sum=k+3 := by unfold k;omega
  have hw₁ := hf.parameters.1
  have hs := h.space
  have hw : 5≤card W := by unfold k at *;unfold initialPrice at hs;split at hs <;> omega
  have hD : b+1-q+q=b+1 := by omega
  obtain ⟨U,hi,hl,hu,hd⟩ := hf.retain hA hB hb he ht hD hw hq hh hη₀
  have hx := edgePalette h₂ hs.1 hb hη hc
  rw [show F.sum-3=k by omega] at hx
  have h₄ : card U≤k+2 := by
    have h₅ := cardMono hi
    have h₆ := cardOutside (unionV A B)
    rw [←hf.rows] at h₆;omega
  have h₇ := chooseMonotone (show 4≤retainP q-1 by unfold retainP retainR;omega)
  have h₈ : card U≤k :=
    retainedSize hf.full (by omega) hd (by unfold k;omega) (by unfold k;omega) h₄
      (by rw [show chooseTwo 4=6 from rfl] at h₇;omega) h₂ hk hs.1 hno
  have h₉ := hf.transition (by omega)
  unfold edgeBand at h₉
  rw [hb,show F.sum-3=k by omega,hη] at h₉
  refine ⟨c,q,b,η,k,s,card W,G,U,W,h.mixed,h₂,hk,hq,hh,by omega,rfl,rfl,
    hw,by omega,by simpa using h₉,hx.1,hx.2,hno,hf.full,hl,h₈,hd,hu,
    fun i hw hu => hf.exposed.off _ hw (hi _ hu),rfl,hf.freeRows,?_⟩
  have hr := hf.bill hA hB hb he ht hD (show 0≤2 by omega) (by omega)
    (show 0≤1 by omega) (show 0+0≤0 by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at hr
  have h₁₀ := contactsAll G (unionV A B)
  rw [←hf.rows,hf.freeRows.insideZero,repSize hf.full] at h₁₀
  rw [show outside W=unionV A B by rw [hf.rows];funext i;apply propext; simp [outside]]
  omega

end
end MixedForest
