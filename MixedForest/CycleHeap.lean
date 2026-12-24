import MixedForest.DeepRuns

/-! # Counting residual edges in a partly retained set of cycle vertices -/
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

theorem countUnion (G : Graph n) (ha : apart A B) :
    countIn G (unionV A B)=countIn G A+countIn G B+contacts G A B := by
  have he : diffV (unionV A B) A=B := by
    funext i;apply propext;unfold diffV unionV;unfold apart at ha;grind
  rw [splitRect G (show inside A (unionV A B) from fun _ h => .inl h),he]

theorem contactsIn (G : Graph n) (ha : inside A B) : contacts G T A≤contacts G T B := by
  apply monoSize
  rintro e ⟨he,hh|hh⟩
  · exact ⟨he,.inl ⟨hh.1,ha _ hh.2⟩⟩
  exact ⟨he,.inr ⟨ha _ hh.1,hh.2⟩⟩

theorem omissionCost (G : Graph n) (ha : apart O B) (ht : card O+card B≤m) :
    countIn G (unionV O B)+chooseTwo (card O+1) ≤ countIn G B+card O*m := by
  rw [countUnion G ha]
  have := contactsBound G ha
  have := countCap G O
  have := twiceChoose (card O)
  have := twiceChoose (card O+1)
  have := Nat.mul_le_mul_left (card O) ht
  grind

def deepAllowance (v w M : Nat) :=
  w*min w v + (w+min w v)*(v-w) + chooseTwo (v-w) +
    (M-v-w-1)*min (v-w) (v/2)


namespace Spine
variable (sp : Spine G C x f A I B p w)
include sp


theorem rimCost (hT : inside T (diffV B I)) :
    countIn G (unionV I T) ≤ w*card T := by
  have hi : apart I T := fun _ h h' => (hT _ h').2 h
  have h₁ : noCross G T T := fun _ _ h h' => sp.cost.other _ _ (hT _ h).1 (hT _ h').1
  have h₂ : noCross G (middleRows I B) T :=
    fun _ _ h h' => sp.cost.other _ _ h.2 (hT _ h').1
  rw [countUnion G hi,sp.cost.clean.insideZero,h₁.insideZero,
    contacts_split G (show inside (middleRows I B) I from fun _ h => h.1) hi,h₂.zero]
  have he : diffV I (middleRows I B)=diffV I B := by
    funext i;apply propext;unfold diffV middleRows;grind
  rw [he,Nat.zero_add,Nat.zero_add,←sp.breaks]
  exact contactsBound G (fun _ h h' => hi _ h.1 h')

theorem deepCost (hT : inside T (diffV B I)) (hy : inside Y (depths C A I B))
    (hu : runs f Y≤w) (ho : apart W (verts C)) (hx : W x)
    (hv : card T=min w k) (hd : card Y=k-w)
    (hm : p+k+card W≤m) :
    countIn G (unionV (unionV I T) Y)+contacts G W Y≤deepAllowance k w m := by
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
  have hc := sp.rimCost hT
  rw [hv] at hc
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
end Spine

end
end MixedForest
