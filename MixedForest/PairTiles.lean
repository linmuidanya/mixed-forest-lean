import MixedForest.ManyNumbers

/-! # Starters made of triples and disjoint edges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {Z : VSet n}

theorem twosSum (t : Nat) : (twos t).sum=2*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [twos_step,List.sum_cons,ih];omega

theorem Tiles.peelPair (h : Tiles G Z (2::J)) :
    ∃ a b, Z a ∧ Z b ∧ adj G a b ∧ Tiles G (diffV Z (verts [a,b])) J := by
  obtain ⟨P,hp,hl,hr⟩ := h.rest (by decide)
  match P with
  | a::b::[] => exact ⟨a,b,hp.2.2.1 a (by simp [verts]),hp.2.2.1 b (by simp [verts]),(headAdj hp).1,hr⟩
  | [] | [_] | _::_::_::_ => simp at hl

theorem Tiles.pairAt (h : Tiles G Z (twos (t+1))) (ha : Z a) :
    ∃ b, Z b ∧ adj G a b ∧ Tiles G (diffV Z (verts [a,b])) (twos t) := by
  induction t generalizing Z with
  | _ =>
    rw [twos_step] at h
    obtain ⟨u,v,hu,hv,had,hr⟩ := h.peelPair
    by_cases he : a=u
    · subst a; exact ⟨v,hv,had,hr⟩
    by_cases hf : a=v
    · subst a
      rw [show verts [u,v]=verts [v,u] by funext;apply propext;simp [verts,or_comm]] at hr
      exact ⟨u,hu,adjSym had,hr⟩
    have hx : diffV Z (verts [u,v]) a := ⟨ha,by simp [verts,he,hf]⟩
    first
    | have hh := removeOneCard hx
      have hh' := hr.2
      change 0=_ at hh'
      omega
    | rename_i t ih
      obtain ⟨b,hb,hj,ht⟩ := ih hr hx
      have hp := (Tiles.ofPath (pathOfAdj had)).plus ht
        (fun _ hh h' => h'.1.2 hh)
      change Tiles G (unionV (verts [u,v])
          (diffV (diffV Z (verts [u,v])) (verts [a,b]))) (2::twos t) at hp
      have hy : unionV (verts [u,v]) (diffV (diffV Z (verts [u,v])) (verts [a,b])) =
          diffV Z (verts [a,b]) := by
        funext j;apply propext;simp [diffV,unionV,verts] at *;grind
      rw [hy,←twos_step] at hp
      exact ⟨b,hb.1,hj,hp⟩

theorem Tiles.pairSplit (h : Tiles G S (batch k t)) :
    ∃ Z B, Tiles G Z (twos t) ∧ Tiles G B (threes k) ∧ apart Z B ∧ S=unionV Z B := by
  induction t generalizing S with
  | zero =>
    let E : VSet n := fun _ => False
    exact ⟨E,S,⟨⟨[],⟨rfl,by simp⟩,by simp [inside,verts],by simp⟩,
      by rw [show E=verts [] by funext;apply propext;simp [E,verts],cardList (by simp)];rfl⟩,h,fun _ hh => hh.elim,
        by funext;apply propext;simp [unionV,E]⟩
  | succ t ih =>
    rw [batch_step] at h
    obtain ⟨x,y,hx,hy,he,hr⟩ := h.peelPair
    obtain ⟨Z,B,hZ,hB,hap,hU⟩ := ih hr
    have hI (v : Fin n) : S v ∧ ¬verts [x,y] v ↔ Z v ∨ B v := by
      exact (congrFun hU v).to_iff
    have h1 : apart (verts [x,y]) Z := fun v hv hh => ((hI v).mpr (.inl hh)).2 hv
    have h2 : apart (verts [x,y]) B := fun v hv hh => ((hI v).mpr (.inr hh)).2 hv
    refine ⟨_,B,(Tiles.ofPath (pathOfAdj he)).plus hZ h1,hB,?_,?_⟩
    · exact fun v h₀ hb => h₀.elim (fun hv => h2 v hv hb) (fun hv => hap v hv hb)
    funext v;apply propext;have := hI v;simp [unionV,verts] at *;grind

theorem contactsMin {A : VSet n} (h : apart A B) (hd : ∀ x, A x → k ≤ card (into G B x)) :
    k * card A ≤ contacts G A B := by
  by_cases hp : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hp
    have hh := removeOneCard hx
    have ht := contactsMin (A:=without A x)
      (fun _ h₁ => h _ h₁.1) (fun _ h₁ => hd _ h₁.1)
    rw [contacts_step G h hx,←hh,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add ht (hd _ hx)
  rw [show card A=0 by omega,Nat.mul_zero];omega
termination_by card A
decreasing_by omega

theorem contactsAt (h : apart A B) (hd : ∀ x, A x → k ≤ card (into G B x))
    (he : contacts G A B ≤ k * card A) (hx : A x) : card (into G B x)=k := by
  have ht := contactsMin (G:=G) (A:=without A x) (B:=B) (k:=k)
    (fun _ h₁ => h _ h₁.1) (fun _ h₁ => hd _ h₁.1)
  rw [contacts_step G h hx,←removeOneCard hx,Nat.mul_add,Nat.mul_one] at he
  have := hd _ hx;omega

theorem contactsMax {A : VSet n} (h : apart A B) (hd : ∀ x, A x → card (into G B x) ≤ k) :
    contacts G A B ≤ k * card A := by
  by_cases hp : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hp
    have hh := removeOneCard hx
    have ht := contactsMax (A:=without A x)
      (fun _ h₁ => h _ h₁.1) (fun _ h₁ => hd _ h₁.1)
    rw [contacts_step G h hx,←hh,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add ht (hd _ hx)
  have hh := bipartMax G h
  rw [show card A=0 by omega,Nat.zero_mul] at hh
  exact Nat.le_trans hh (Nat.zero_le _)
termination_by card A
decreasing_by omega

theorem Tiles.contactsPerTriple (h : Tiles G B (threes k)) (ha : apart B W)
    (hc : ∀ x y z, memberTriple G B k x y z → contacts G (verts [x,y,z]) W ≤ t) :
    contacts G B W ≤ k*t := by
  induction k generalizing B with
  | zero =>
    have he := h.2
    have hh := bipartMax G ha
    rw [show card B=0 from he.symm,Nat.zero_mul] at hh
    exact Nat.le_trans hh (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨x,y,z,ht⟩ := tripleChoice h
    have hi := ht.1.2.2.1
    rw [contacts_split G hi ha,Nat.succ_mul,Nat.add_comm (k*t)]
    exact Nat.add_le_add (hc _ _ _ ht)
      (ih ht.2 (fun _ h => ha _ h.1) fun a b v hv => hc a b v (tripleKeep h ht hv))

end
end MixedForest
