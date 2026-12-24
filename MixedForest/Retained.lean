import MixedForest.CycleHeap

/-! # Retaining all the successors and a trimmed set of interiors -/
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

theorem splitContacts (G : Graph n) (hh : apart A B) (ha : apart W (unionV A B)) :
    contacts G W (unionV A B)=contacts G W A+contacts G W B := by
  have he : diffV (unionV A B) A=B := by
    funext i;apply propext;unfold diffV unionV;unfold apart at hh;grind
  rw [contacts_comm,contacts_split G
    (show inside A (unionV A B) from fun _ hi => .inl hi) (fun i hi hj => ha i hj hi),
    he,contacts_comm,contacts_comm G B W]

structure IndicesLeft (C : WalkList n) (A I B : VSet n) (f : Fin n → Fin n)
    (K O T Y : VSet n) (a k w : Nat) : Prop where
  om : inside O A
  last : inside T (diffV B I)
  middle : inside Y (depths C A I B)
  width : runs f Y≤w
  amount : card O=a
  orig : card T=min w k
  deep : card Y=k-w
  join : K=unionV O (unionV (unionV I T) Y)


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp


theorem retention (ha : a≤p) (hp : 1≤p) (hk : 2*p+k≤C.length) :
    ∃ K O T Y, IndicesLeft C A I B f K O T Y a k w := by
  have hh := sp.counts
  obtain ⟨O,ho,he⟩ := smallerSet (A:=A) (k:=a) (by rw [sp.cost.marks];omega)
  have hT : card (diffV B I)=w := by
    rw [reverseGap (sp.cost.right.trans sp.cost.left.symm),sp.breaks]
  obtain ⟨T,ht,hk'⟩ := smallerSet (A:=diffV B I) (k:=min w k) (by omega)
  obtain ⟨Y,hy,hc,hr⟩ := sp.turn.trim (Z:=depths C A I B) (diff_in _ _) (by omega)
    (k:=card (depths C A I B)-(k-w)) (by omega)
  exact ⟨_,_,_,_,ho,ht,hy,Nat.le_trans hr sp.residual,he,hk',by omega,rfl⟩

theorem retained (hh : IndicesLeft C A I B f K O T Y a k w) :
    inside I K ∧ inside K (verts C) ∧ card K=a+p+k ∧
    card (unionV (unionV I T) Y)=p+k ∧ apart O (unionV (unionV I T) Y) ∧
    apart (unionV I T) Y := by
  have hc := sp.cost
  have hi : apart I T := fun _ h h' => (hh.last _ h').2 h
  have hu : inside (unionV I T) (unionV I B) := fun _ h =>
    h.elim Or.inl (fun h' => .inr (hh.last _ h').1)
  have hy : apart (unionV I T) Y :=
    fun _ h h' => (hh.middle _ h').2 (.inr (hu _ h))
  have ho : apart O (unionV (unionV I T) Y) := by
    rintro i h (h'|h')
    · exact (hu _ h').elim (hc.leftGap _ (hh.om _ h)) (hc.rightGap _ (hh.om _ h))
    exact (hh.middle _ h').2 (.inl (hh.om _ h))
  rw [hh.join,sizeDisjoint ho,sizeDisjoint hy,sizeDisjoint hi,hh.amount,hh.orig,hh.deep,hc.left]
  exact ⟨fun _ h => .inr (.inl (.inl h)),
    onUnion (fun _ h => hc.inA _ (hh.om _ h)) (onUnion
      (onUnion hc.inI (fun _ h => hc.inJ _ (hh.last _ h).1))
      (fun _ h => (hh.middle _ h).1)),by omega,by omega,ho,hy⟩

theorem retainedPrice (hh : IndicesLeft C A I B f K O T Y a k w)
    (ho : apart W (verts C)) (hx : W x) (hm : p+k+card W+a≤m) :
    countIn G (unionV W K)+chooseTwo (a+1) ≤ a*m+deepAllowance k w (m-a)+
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
  have hv := sp.deepCost hh.last hh.middle hh.width ho hx hh.orig hh.deep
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

end
end MixedForest
