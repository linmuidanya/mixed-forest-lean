import MixedForest.StackBill

/-! # A crossing estimate in terms of low-degree occupied positions -/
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


theorem contactsUnion (G : Graph n) (h : apart A B) (ha : apart W (unionV A B)) :
    contacts G W (unionV A B)=contacts G W A+contacts G W B := by
  have he : diffV (unionV A B) A=B := by
    funext i;apply propext;unfold diffV unionV;unfold apart at h;grind
  rw [contacts_comm,contacts_split G
    (show inside A (unionV A B) from fun _ hi => .inl hi) (fun i hi hj => ha i hj hi),
    he,contacts_comm,contacts_comm G B W]

theorem FoldIncident.bill {s : Nat} (h : FoldIncident c F G W A B a J)
    (hA : BestTile G W A [2*a+2]) (hB : BestTile G W B J)
    (hb : matchingBudget F=b+2) (hq : oddCount F=q)
    (ht : 2≤a) (hD : D+q=b+1) (hr : r≤2) (hw : 2*r+5≤card W) (hμ : μ≤1)
    (hs : r+μ≤s) :
    UsesColors c+r*D+μ ≤ countIn G (unionV A B)+D*card W+
      3*(q-1)+(s)*card (lowIn G b (unionV A B)) := by
  have hn := peelForbidden h.toSingleFold h.large h.lengths (by omega)
    (by rw [←perm_value h.order];exact h.price) h.least.host
  have ha := h.twoExceptions hb
  have hu := h.toSingleFold.stack.bill hB h.lengths hn ha hr hw
  obtain ⟨P,hp,hl,he⟩ := h.folded.first (by omega)
  have h₁ : BestTile G W (verts P) [2*a+2] := he.symm ▸ hA
  have hv := foldedBill h.toSingleFold hp hl he ha ht (h₁.sites hp hl b) hr hw hμ
  have hh := contactsAll G (unionV A B)
  have hw' := h.exposed.off
  rw [repSize h.full,←h.rows,h.freeRows.insideZero,contactsUnion G h.split hw'] at hh
  have hm := h.parameters
  have hg := lengthFloor h.lengths
  have hd : D=a-1+(matchingBudget J-oddCount J) := by omega
  have hq' : q-1=oddCount J := by omega
  have hA' := Nat.mul_le_mul_right (card (lowIn G b A)) hs
  have hB' := Nat.mul_le_mul_right (card (lowIn G b B)) (show r≤s by omega)
  rw [hd,hq',lowUnion G b h.split,Nat.mul_add,Nat.add_mul,Nat.mul_add (s)]
  omega

end
end MixedForest
