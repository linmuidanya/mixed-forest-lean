import MixedForest.RichCore

/-! # Incidences between two disjoint vertex sets -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


def contacts (G : Graph n) (A B : VSet n) : Nat := size (bipart G A B)

theorem contacts_comm (G : Graph n) (A B : VSet n) : contacts G A B=contacts G B A := by
  have he : bipart G A B=bipart G B A := by funext e;apply propext; unfold bipart;grind
  unfold contacts;rw [he]

theorem edgeAdj {e : Edge n} (h : G e) : adj G e.val.1 e.val.2 :=
  ⟨e,by simp [edgeBetween,e.property],h⟩

theorem graphNull (he : ∀ e, ¬G e) : size G=0 := by
  have hz : edges G=[] := List.eq_nil_iff_forall_not_mem.mpr fun e h => he e ((memEdges e).mp h)
  unfold size;rw [hz];rfl

def noCross (G : Graph n) (A B : VSet n) : Prop :=
  ∀ x y, A x → B y → ¬adj G x y

theorem noCross.flip (h : noCross G A B) : noCross G B A :=
  fun x y hx hy ha => h y x hy hx (adjSym ha)

theorem noCross.zero (h : noCross G A B) : contacts G A B=0 := by
  apply graphNull
  rintro e ⟨he,h'|h'⟩
  · exact h _ _ h'.1 h'.2 (edgeAdj he)
  exact h.flip _ _ h'.1 h'.2 (edgeAdj he)

theorem noCross.insideZero (h : noCross G A A) : countIn G A=0 :=
  graphNull fun _ he => h _ _ he.2.1 he.2.2 (edgeAdj he.1)

theorem contacts_split (G : Graph n) (hh : inside A B) (ha : apart B W) :
    contacts G B W=contacts G A W+contacts G (diffV B A) W := by
  refine splitSize _ _ _ ?_ ?_
  · intro e;have := hh e.val.1; have := hh e.val.2;unfold bipart diffV;grind
  intro e;have := ha e.val.1;have := ha e.val.2;unfold bipart diffV;grind

theorem contacts_step (G : Graph n) (hap : apart B W) (hx : B x) :
    contacts G B W = contacts G (without B x) W + card (into G W x) :=
  fklvSplit G hap hx

theorem contacts_hub (ha : apart B W) (hh : ∀ x y, B x → W y → adj G x y → x=a) :
    contacts G B W ≤ card W := by
  by_cases hx : B a
  · have hz : noCross G (without B a) W := fun _ _ h1 h2 h => h1.2 (hh _ _ h1.1 h2 h)
    rw [contacts_step G ha hx,hz.zero,Nat.zero_add]
    exact intoCap _ _ _
  have hz : noCross G B W := fun _ _ h1 h2 h => hx ((hh _ _ h1 h2 h) ▸ h1)
  rw [hz.zero];omega

theorem contactsAll (G : Graph n) (S : VSet n) :
    size G = countIn G S + countIn G (outside S) + contacts G (outside S) S := by
  have h := splitEdges (S:=allV n) (A:=S) G (fun _ _ => trivial)
  have he : diffV (allV n) S = outside S := by funext v;apply propext; simp [diffV,allV,outside]
  rw [he,countAllEdges] at h
  rw [contacts_comm];exact h

theorem contacts_subset (h : apart B W)
    (ht : ∀ x y, B x → W y → adj G x y → A y) (ha : inside A W) :
    contacts G B W = contacts G B A := by
  have hz : noCross G (diffV W A) B := fun y x hy hx hh => hy.2 (ht _ _ hx hy.1 (adjSym hh))
  rw [contacts_comm,contacts_split G ha (fun _ hw hb => h _ hb hw),hz.zero,Nat.add_zero,contacts_comm]

theorem contactsEdge (hx : B x) (hy : W y) (ha : adj G x y) :
    1 ≤ contacts G B W := by
  obtain ⟨e,he,hg⟩ := ha
  have h1 := pairVertices he
  have hh : e ∈ edges (bipart G B W) := (memEdges _).mpr
    ⟨hg,by grind⟩
  exact List.length_pos_of_mem hh


theorem splitRect (G : Graph n) (ha : inside A S) :
    countIn G S=countIn G A+countIn G (diffV S A)+contacts G A (diffV S A) :=
  splitEdges G ha

theorem intoOutside (G : Graph n) (hx : ¬ S x)
    (hh : noCross G (outside S) (outside S)) :
    card (into G S x) = deg G x := by
  have he : into G S x = neighbors G x := by
    funext v; apply propext
    exact ⟨fun hv => hv.2,fun hv => ⟨Classical.byContradiction fun hn => hh _ _ hx hn hv,hv⟩⟩
  rw [he];rfl

theorem contactsVertexBound (hx : ¬ S x)
    (hi : noCross G (outside S) (outside S))
    (hm : ∀ z, 0 < deg G z) (hn : card S+2 ≤ n) :
    deg G x+1 ≤ contacts G (outside S) S := by
  have ha : apart (outside S) S := fun v hv he => hv he
  have h1 := removeOneCard (X:=outside S) hx
  have h2 := cardOutside S
  obtain ⟨y,hy⟩ := cardPos (S:=without (outside S) x) (by omega)
  obtain ⟨z,hz⟩ := cardPos (S:=into G S y) (by rw [intoOutside G hy.1 hi];exact hm _)
  have h3 := contactsEdge hy hz.1 hz.2
  rw [contacts_step G ha hx,intoOutside G hx hi];omega

theorem rectTrianglePrice (ha : inside A S) (hB : inside B S) (hap : apart A B)
    (h0 : noCross G A B) (hl : ∀ v, A v → degreeIn G S v + 1 ≤ i) (hi : 1≤i) :
    2 * countIn G S + card A * (card S+card B) ≤ 2 * chooseTwo (card S) + card A * i := by
  have ht : inside B (diffV S A) := fun _ h => ⟨hB _ h,fun h' => hap _ h' h⟩
  have h1 := cardSubtract ha
  have h2 := cardSubtract ht
  have hs := splitRect G ha
  rw [contacts_comm,contacts_split G ht (fun _ h h' => h.2 h'),h0.flip.zero] at hs
  have h3 : contacts G (diffV (diffV S A) B) A ≤ card (diffV (diffV S A) B) * card A :=
    bipartMax G (fun _ h h' => h.1.2 h')
  have h4 := lowCharge (G:=G) ha (k:=i-1) (fun v hv => by have := hl v hv;omega)
  rw [Nat.sub_mul,Nat.one_mul] at h4
  have h5 := Nat.mul_le_mul_right (card A) hi
  have h6 := countCap G (diffV S A)
  have h7 := twiceChoose (card S)
  have h8 := twiceChoose (card (diffV S A))
  rw [←h1] at h7 ⊢
  have h9 := congrArg (· * card A) h2
  grind


theorem exposedImpossible (hr : rep c G) (h2 : 2 ∈ F) (h3 : 3 ∈ F)
    (ht : card S+1 = F.sum) (hn : F.sum ≤ n) (hs : 10 ≤ card S)
    (hc : chooseTwo (card S-2)+2 ≤ UsesColors c) (hno : ¬HasRainbowCopy c F)
    (hi : noCross G (outside S) (outside S))
    (hA : inside A S) (hB : inside B S) (hap : apart A B)
    (h0 : noCross G A B) (hb : card B=4)
    (hp : contacts G (outside S) S ≤ card A)
    (hl : ∀ v, A v → degreeIn G S v + 1 ≤ contacts G (outside S) S)
    (hp' : 1 ≤ contacts G (outside S) S) : False := by
  have he := contactsAll G S
  rw [repSize hr,hi.insideZero] at he
  obtain ⟨v,hv⟩ := cardPos (S:=A) (by omega)
  have hV := hA v hv
  have h1 := removeOneCard hV
  have h2' := corePrice hr h2 h3 hn (S:=without S v) (by omega) (by omega)
    (by rw [show card (without S v)-1 = card S-2 by omega];exact hc) hno
  have h3' := nextChoose (card S-2)
  have h4 := nextChoose (card S-1)
  rw [show card S-1+1=card S by omega] at h4
  rw [show card S-2+1=card S-1 by omega] at h3'
  rw [show card (without S v)=card S-1 by omega] at h2'
  have h5 := eraseCount G S v
  have h6 := hl v hv
  generalize hpdef : contacts G (outside S) S=p at *
  have hlo : 4 ≤ p := by omega
  have hh := cardSubtract hA
  have hh' := cardMono (show inside B (diffV S A) from fun _ h =>
    ⟨hB _ h,fun h' => hap _ h' h⟩)
  have hu : p+4 ≤ card S := by omega
  have h7 := rectTrianglePrice hA hB hap h0 hl hp'
  rw [hb] at h7
  have h8 := Nat.mul_le_mul_right (card S+4-p) hp
  rw [Nat.mul_sub,Nat.mul_sub] at h8
  have h10 := Nat.mul_le_mul_left (card A) (show p ≤ card S+4 by omega)
  change UsesColors c = countIn G S + 0 + p at he
  have h11 : 2*countIn G S+p*(card S+4) ≤ 2*chooseTwo (card S)+p*p := by omega
  have h12 : 2*chooseTwo (card S)+10 ≤ 2*countIn G S + 4*card S + 2*p := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hlo
  have h14 := Nat.mul_le_mul_left t hu
  suffices p*(card S+4) > 4*card S+2*p+p*p-10 by omega
  clear hpdef
  subst p
  grind

end
end MixedForest
