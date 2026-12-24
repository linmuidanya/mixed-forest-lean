import MixedForest.IntegerGaps

/-! # Retain the actual cost inside the union of the two rim sets -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}

namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp

theorem deepRebate (hT : inside T (diffV B I)) (hy : inside Y (depths C A I B))
    (hu : runs f Y≤w) (ho : apart W (verts C)) (hx : W x)
    (hv : card T=min w k) (hd : card Y=k-w)
    (hm : p+k+card W≤m) :
    countIn G (unionV (unionV I T) Y)+contacts G W Y+w*min w k≤countIn G (unionV I B)+deepAllowance k w m := by
  have hi : apart I T := fun _ h h' => (hT _ h').2 h
  have hj : apart (unionV I T) Y := by
    intro i h h'
    exact (hy _ h').2 (.inr (h.elim Or.inl (fun hh => .inr (hT _ hh).1)))
  have hs : inside (middleRows I B) (unionV I T) := fun _ h => .inl h.1
  have hh := cardSubtract hs
  rw [sizeDisjoint hi,sp.cost.left,hv] at hh
  have he : card (diffV (unionV I T) (middleRows I B))=w+min w k := by
    have := sp.sharedCount;omega
  have hw : apart W Y := fun _ h h' => ho _ h (hy _ h').1
  have hc : countIn G (unionV I T) ≤ countIn G (unionV I B) := by
    have hi : inside (unionV I T) (unionV I B) :=
      fun i hi => hi.elim Or.inl (fun h => .inr (hT _ h).1)
    have := splitRect G hi;omega
  have h₁ := contactsMax (G:=G) (show apart (middleRows I B) Y from fun _ h => hj _ (hs _ h))
    (fun _ h => sp.spareLimit hy hu (.inr h))
  have h₂ := contactsBound G (show apart (diffV (unionV I T) (middleRows I B)) Y from
    fun _ h => hj _ h.1)
  have h₃ := contactsMax (G:=G) (show apart (without W x) Y from fun _ h => hw _ h.1)
    (fun _ h => sp.spareLimit hy hu (.inl (ho _ h.1)))
  have h₄ := countCap G Y
  have h₅ := removeOneCard hx
  have h₆ : card (middleRows I B)+card (without W x) ≤ m-k-w-1 := by
    have := sp.sharedCount;omega
  have h₇ := Nat.mul_le_mul_left (min (k-w) (k/2)) h₆
  rw [he,hd] at h₂
  have h' : min (card Y) ((card Y+w)/2)=min (k-w) (k/2) := by omega
  rw [h'] at h₁ h₃
  rw [hd] at h₄
  rw [countUnion G hj,contacts_split G hs hj,contacts_step G hw hx,sp.noDeep hy]
  unfold deepAllowance
  grind

theorem retainedRebate (hh : IndicesLeft C A I B f K O T Y a k w)
    (ho : apart W (verts C)) (hx : W x) (hm : p+k+card W+a≤m) :
    countIn G (unionV W K)+chooseTwo (a+1)+w*min w k ≤ countIn G (unionV I B)+a*m+deepAllowance k w (m-a)+
      countIn G W+contacts G W (unionV I B) := by
  obtain ⟨_,hK,_,he,ha,hj⟩ := sp.retained hh
  let U:=unionV (unionV I T) Y
  have hu : inside U (verts C) := by
    rw [hh.join] at hK;exact fun _ h => hK _ (.inr h)
  have hw : apart W U := fun _ h h' => ho _ h (hu _ h')
  have oh : apart O (unionV W U) := by
    rintro i hi (h|h)
    · exact ho _ h (sp.cost.inA _ (hh.om _ hi))
    exact ha _ hi h
  have hv := sp.deepRebate hh.last hh.middle hh.width ho hx hh.orig hh.deep
    (m:=m-a) (by omega)
  have hr := omissionCost G (m:=m) oh (by rw [sizeDisjoint hw,hh.amount];unfold U;omega)
  have h' := contactsIn G (T:=W) (A:=unionV I T) (B:=unionV I B)
    (fun _ h => h.elim Or.inl (fun h' => .inr (hh.last _ h').1))
  have hk : unionV W K=unionV O (unionV W U) := by
    rw [hh.join];funext i;apply propext;unfold U unionV;grind
  rw [hk]
  rw [countUnion G hw,hh.amount] at hr
  unfold U at hr hw ⊢
  rw [splitContacts G hj hw] at hr
  omega

end Spine

namespace Scene
variable (h : Scene c F q b η 𝒯 G C R S W x f p d A I B w L r)
include h

theorem secondRebate (hp : 1≤p) :
    countIn R (outside L)+w*min w (C.length-p-b-(p-b))≤countIn G (unionV I B)+coreTerms C.length b p w (n-b)+
      surcharge G R S W (unionV I B) := by
  have ht := h.lengths;have := h.lower
  obtain ⟨K,O,T,Y,hh⟩ := h.trace.retention (a:=p-b) (k:=C.length-p-b-(p-b))
    (by omega) hp (by omega)
  obtain ⟨hi,hK,he,_⟩ := h.trace.retained hh
  have := h.trace.retainedRebate hh h.separation (h.chosen hp) (m:=n-b) (by omega)
  have := h.compare hK hi (by omega)
  simp only [coreTerms,surcharge]
  omega

end Scene

end
end MixedForest
