import MixedForest.SeatLoss

/-! # Counting vertices released by a triple exchange -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Q : VSet n} {ℓ : Nat}

theorem cardConsIn {P : WalkList n} (hd : (x::P).Nodup) (S : VSet n) :
    card (interSet (verts (x::P)) S) =
      (if S x then 1 else 0) + card (interSet (verts P) S) := by
  have hx := (List.nodup_cons.mp hd).1
  by_cases hs : S x
  · have hh : interSet (verts (x::P)) S x := ⟨by simp [verts], hs⟩
    have he := removeOneCard hh
    have hu : without (interSet (verts (x::P)) S) x=interSet (verts P) S := by
      funext v;apply propext;unfold without interSet verts;simp;grind
    rw [hu] at he;rw [ite_eq_left hs];omega
  have hv : interSet (verts (x::P)) S=interSet (verts P) S := by
    funext v;apply propext;unfold interSet verts;simp;grind
  simp [hv,hs]

theorem tripleCardIn (hd : [a,b,z].Nodup) (S : VSet n) :
    card (interSet (verts [a,b,z]) S) =
      (if S a then 1 else 0) + (if S b then 1 else 0) + (if S z then 1 else 0) := by
  have h0 := cardMono (show inside (interSet (verts ([] : List (Fin n))) S) (verts []) from
    fun _ h => h.1)
  rw [cardList (by simp)] at h0
  have hh := (List.nodup_cons.mp hd).2
  rw [cardConsIn hd,cardConsIn hh,cardConsIn (by simp),Nat.le_zero.mp h0]
  omega

theorem BestFold.individual (h : BestFold G Q B (k+1)) (hm : ∀ z, 0 < deg G z)
    (hn : card (unionV Q B)+2 ≤ n)
    (ht : memberTriple G B (k+1) a b z)
    (hx : outside (unionV Q B) x) :
    card (into G (verts [a,b,z]) x) ≤
      card (interSet (verts [a,b,z]) (exposedLow G Q (unionV Q B))) := by
  let E := exposedLow G Q (unionV Q B)
  have h₁ := (headAdj ht.1).1
  have h₂ := lastAdj ht.1
  obtain ⟨ha,hb,hz,hab,haz,hbz⟩ := tripleOn ht.1
  have hxa : x ≠ a := fun e => hx (.inr (e.symm ▸ ha))
  have hxb : x ≠ b := fun e => hx (.inr (e.symm ▸ hb))
  have hxz : x ≠ z := fun e => hx (.inr (e.symm ▸ hz))
  have hE₁ : adj G x a ∨ adj G x b → E z := by
    rintro (hh|hh)
    · exact h.exchange hm hn ht hx (by simp [verts])
        (path3 (S:=allV n) trivial trivial trivial hh h₁ hxb)
        (by intro i;simp [verts];grind)
    exact h.exchange hm hn ht hx (by simp [verts])
      (path3 (S:=allV n) trivial trivial trivial hh (adjSym h₁) hxa)
      (by intro i;simp [verts];grind)
  have hE₂ : adj G x z ∨ adj G x b → E a := by
    rintro (hh|hh)
    · exact h.exchange hm hn ht hx (by simp [verts])
        (path3 (S:=allV n) trivial trivial trivial hh (adjSym h₂) hxb)
        (by intro i;simp [verts];grind)
    exact h.exchange hm hn ht hx (by simp [verts])
      (path3 (S:=allV n) trivial trivial trivial hh h₂ hxz)
      (by intro i;simp [verts];grind)
  have hE₃ : adj G x a → adj G x z → E b :=
    fun h₃ h₄ => h.exchange hm hn ht hx (by simp [verts])
      (path3 (S:=allV n) trivial trivial trivial (adjSym h₃) h₄ haz)
      (by intro i;simp [verts];grind)
  change card (interSet (verts [a,b,z]) (adj G x)) ≤ card (interSet (verts [a,b,z]) E)
  rw [tripleCardIn ht.1.2.1, tripleCardIn ht.1.2.1]
  grind

theorem BestFold.allSwaps (h : BestFold G Q B (k+1)) (hm : ∀ z, 0 < deg G z)
    (hn : card (unionV Q B)+2 ≤ n)
    (hnd : ∀ a b z, memberTriple G B (k+1) a b z →
      ∀ x y, outside (unionV Q B) x → outside (unionV Q B) y → x≠y →
        adj G x b → adj G y b → False) :
    contacts G B (outside (unionV Q B)) ≤ card (interSet B (exposedLow G Q (unionV Q B))) := by
  apply h.rest.contactsTriples h.right
  intro a b z ht
  let A := verts [a,b,z]
  let W := outside (unionV Q B)
  have ha : apart W A := fun i hi hi' => h.right _ (ht.1.2.2.1 _ hi') hi
  by_cases he : noCross G W A
  · rw [contacts_comm,he.zero];omega
  obtain ⟨x,p,hx,hp,had⟩ : ∃ x p, W x ∧ A p ∧ adj G x p :=
    Classical.byContradiction fun hn => he fun x p hx hp had => hn ⟨x,p,hx,hp,had⟩
  have he' : noCross G (without W x) A := by
    intro y q hy hq hf
    obtain ⟨rfl,rfl⟩ := h.common ht hx hy.1 hy.2.symm hp hq had hf
    exact hnd a _ z ht x y hx hy.1 hy.2.symm had hf
  rw [contacts_comm,contacts_step G ha hx,he'.zero,Nat.zero_add]
  exact h.individual hm hn ht hx

end
end MixedForest
