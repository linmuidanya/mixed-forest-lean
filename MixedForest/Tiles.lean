import MixedForest.Rectangles

/-! # An exact packing on a prescribed vertex set -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q : WalkList n}

def Tiles (G : Graph n) (S : VSet n) (F : List Nat) : Prop :=
  Packs G S F ∧ F.sum=card S

theorem Tiles.sub (h : Tiles G S F) (hh : F.Perm J) : Tiles G S J :=
  ⟨h.1.perm hh,(perm_total hh).symm.trans h.2⟩

theorem Tiles.ofPath (h : pathOn G S P) : Tiles G (verts P) [P.length] :=
  ⟨Packs.single (exactSupport h) rfl,by simp [cardList h.2.1]⟩

theorem Tiles.plus (h : Tiles G S F) (h' : Tiles G T J) (ha : apart S T) :
    Tiles G (unionV S T) (F++J) :=
  ⟨h.1.append h'.1 ha,by rw [List.sum_append,h.2,h'.2,partCardSplit ha
    (show ∀ x, unionV S T x ↔ S x ∨ T x from fun _ => Iff.rfl)]⟩

theorem Tiles.rest (h : Tiles G S (k::J)) (hk : 1 ≤ k) :
    ∃ P, pathOn G S P ∧ P.length=k ∧ Tiles G (diffV S (verts P)) J := by
  obtain ⟨⟨ps,⟨hp,hd⟩,hi,hg⟩,hs⟩ := h
  obtain ⟨P,qs,rfl,hP,hq⟩ := List.map_eq_cons_iff.mp hp
  have h₁ : inside (verts P) S := fun _ h => hi _ (List.mem_append_left _ h)
  rw [List.flatten_cons,List.nodup_append] at hd
  have h₂ : inside (verts qs.flatten) (diffV S (verts P)) := fun v hv =>
    ⟨hi _ (List.mem_append_right _ hv),fun h => hd.2.2 v h v hv rfl⟩
  refine ⟨P,⟨List.ne_nil_of_length_pos (by omega),hd.1,h₁,hg _ (by simp)⟩,hP,
    ⟨qs,⟨hq,hd.2.1⟩,h₂,fun p hh => hg _ (by simp [hh])⟩,?_⟩
  have hh := cardSubtract h₁
  rw [cardList hd.1] at hh
  rw [List.sum_cons] at hs;omega

theorem Tiles.first (h : Tiles G S [k]) (hk : 1 ≤ k) :
    ∃ P, pathOn G S P ∧ P.length=k ∧ verts P=S := by
  obtain ⟨P,hP,hl,_⟩ := h.rest hk
  have hs := h.2
  exact ⟨_,hP,hl,eqOfCard hP.2.2.1 (by simp [cardList hP.2.1,hl];simpa using Nat.le_of_eq hs.symm)⟩

theorem tilesByCopy (hr : HasRainbowCopy c F) :
    ∃ G S, rep c G ∧ Tiles G S F := by
  obtain ⟨ps,hp,hc⟩ := hr
  obtain ⟨G,hG,hh⟩ := representativeOfLists hc
  exact ⟨G,verts ps.flatten,hG,⟨ps,hp,fun _ h => h,hh⟩,(copyLength hp).symm⟩

def threes (k : Nat) := List.replicate k 3

theorem threesSum (k : Nat) : (threes k).sum=3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show threes (k+1)=3::threes k from List.replicate_succ,List.sum_cons,ih];omega

theorem threes_step (k : Nat) : threes (k+1)=3::threes k := List.replicate_succ
theorem threes_add (k i : Nat) : threes (k+i) = threes k ++ threes i := by
  induction k with
  | zero => simp [threes]
  | succ k ih =>
    rw [Nat.succ_add,threes_step,ih,threes_step,List.cons_append]

def memberTriple (G : Graph n) (B : VSet n) (k : Nat) (x y z : Fin n) : Prop :=
  pathOn G B [x,y,z] ∧ Tiles G (diffV B (verts [x,y,z])) (threes (k-1))

theorem tripleChoice (hh : Tiles G B (threes (k+1))) :
    ∃ x y z, memberTriple G B (k+1) x y z := by
  rw [threes_step] at hh
  obtain ⟨P,hP,hl,hq⟩ := hh.rest (by decide)
  match P with
  | x::y::z::[] => exact ⟨_,_,_,hP,hq⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

theorem tripleKeep (_h : Tiles G B (threes (k+1)))
    {x y z a b v : Fin n} (ht : memberTriple G B (k+1) x y z)
    (h₁ : memberTriple G (diffV B (verts [x,y,z])) k a b v) :
    memberTriple G B (k+1) a b v := by
  let U := verts [x,y,z]
  let V := verts [a,b,v]
  have hU : inside U B := ht.1.2.2.1
  have hV : inside V (diffV B U) := h₁.1.2.2.1
  have ha : apart U (diffV (diffV B U) V) := fun _ h h' => h'.1.2 h
  have hu : unionV U (diffV (diffV B U) V)=diffV B V := by
    funext i;apply propext;have := hU i;have := hV i;unfold diffV unionV at *;grind
  have hk : 1≤k := by
    have hcard := cardSubtract hV
    have hc := ht.2.2
    change (threes k).sum=card (diffV B U) at hc
    rw [threesSum] at hc
    rw [show card V=3 from cardList h₁.1.2.1] at hcard;omega
  refine ⟨pathWiden h₁.1 (fun _ h => h.1),?_⟩
  have hp := (Tiles.ofPath ht.1).plus h₁.2 ha
  change Tiles G (unionV U (diffV (diffV B U) V)) (3::threes (k-1)) at hp
  rw [hu,←threes_step,Nat.sub_add_cancel hk] at hp
  exact hp


def interSet (X Y : VSet n) : VSet n := fun x => X x ∧ Y x

theorem cardInterSplit (ha : inside A B) (X : VSet n) :
    card (interSet B X)=card (interSet A X) + card (interSet (diffV B A) X) := by
  refine partCardSplit (fun _ h h' => h'.1.2 h.1) ?_
  intro v;have := ha v;unfold interSet diffV;grind

theorem Tiles.contactsTriples (h : Tiles G B (threes k)) (ha : apart B W)
    (hc : ∀ x y z, memberTriple G B k x y z →
      contacts G (verts [x,y,z]) W ≤ card (interSet (verts [x,y,z]) A)) :
    contacts G B W ≤ card (interSet B A) := by
  induction k generalizing B with
  | zero =>
    have he := h.2
    have hh := bipartMax G ha
    rw [show card B=0 from he.symm,Nat.zero_mul] at hh
    unfold contacts;omega
  | succ k ih =>
    obtain ⟨x,y,z,ht⟩ := tripleChoice h
    have hi := ht.1.2.2.1
    rw [contacts_split G hi ha,cardInterSplit hi]
    exact Nat.add_le_add (hc x y z ht) (ih ht.2 (fun _ h => ha _ h.1)
      (fun a b v hv => hc a b v (tripleKeep h ht hv)))

theorem Tiles.contactsConstant (h : Tiles G B (threes k)) (ha : apart B W)
    (hc : ∀ x y z, memberTriple G B k x y z → contacts G (verts [x,y,z]) W ≤ 3) :
    contacts G B W ≤ 3*k := by
  have hi := h.contactsTriples (A:=allV n) ha (by
    intro x y z h
    rw [show interSet (verts [x,y,z]) (allV n)=verts [x,y,z] by
      funext; apply propext; simp [allV,interSet],cardList h.1.2.1]
    exact hc _ _ _ h)
  have hn := h.2
  rw [threesSum] at hn
  exact Nat.le_trans hi (Nat.le_trans (cardMono (show inside (interSet B (allV n)) B from fun _ h => h.1))
    (Nat.le_of_eq hn.symm))

end
end MixedForest
