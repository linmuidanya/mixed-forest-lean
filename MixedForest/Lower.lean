import MixedForest.Hubs

/-! §4, the extra color on the spanning host. We use the two-color
triangle of Fujita, Kaneko, Schiermeyer and Suzuki as implemented by
`EvenForest.tripleColor`. There need not be a spanning perfect matching.
The proof instead isolates a whole component of order three. -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}

theorem full_vertices {p : WalkList n} (hd : p.Nodup) (hl : p.length = n) :
    ∀ z, z ∈ p := by
  intro z
  apply Classical.byContradiction
  intro hz
  have := lenSubset (List.nodup_cons.mpr ⟨hz,hd⟩)
    (r := List.finRange n) fun _ _ => List.mem_finRange _
  rw [List.length_cons,hl,List.length_finRange] at this
  omega

theorem path_incident (p : WalkList n) (hd : p.Nodup) (hl : 2 ≤ p.length)
    (x : Fin n) (hx : x ∈ p) : ∃ e ∈ pathEdges p, incident e x := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    cases p with
    | nil => simp at hl
    | cons b p =>
      have hne : a ≠ b := by simp at hd;grind
      obtain ⟨e,he⟩ := pairExists hne
      have hv := pairEnds (e := e) (x := a) (y := b) (by simp [he])
      rw [pathEdges]
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨e,List.mem_append_left _ (by simp [he]),hv.1⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨e,List.mem_append_left _ (by simp [he]),hv.2.1⟩
      have := List.length_pos_of_mem hx
      obtain ⟨g,hg,hi⟩ := ih (List.nodup_cons.mp hd).2 (by simp; omega) (by simp [hx])
      exact ⟨g,List.mem_append_right _ hg,hi⟩

theorem covered_vertices {ps : List (WalkList n)} (h : IsCopy F ps) (hn : F.sum = n)
    (hh : ∀ k ∈ F, 2 ≤ k) (x : Fin n) : ∃ e ∈ ps.flatMap pathEdges, incident e x := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatten.mp (full_vertices h.2
    (by rw [List.length_flatten,h.1,hn]) x)
  have hd := (List.pairwise_flatten.mp h.2).1 _ hp
  obtain ⟨e,he,hi⟩ := path_incident p hd (hh _ (by rw [← h.1];exact List.mem_map_of_mem hp)) x hx
  exact ⟨e,List.mem_flatMap.mpr ⟨p,hp,he⟩,hi⟩

theorem pathClosed (p : WalkList n) (hd : p.Nodup)
    (hc : ∀ e ∈ pathEdges p, meets S e → endsIn S e) :
    (∀ x ∈ p, S x) ∨ (∀ x ∈ p, ¬ S x) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => by_cases ha : S a <;> simp [ha]
    | cons b p =>
      have hn : a ≠ b := by simp at hd;grind
      obtain ⟨e,he⟩ := pairExists hn
      rw [pathEdges,he,List.singleton_append] at hc
      have hev := pairVertices (e := e) (x := a) (y := b) (by simp [he])
      have hh := hc e (List.mem_cons_self ..)
      have hbi : S a ↔ S b := by unfold meets endsIn at hh;grind
      rcases ih (List.nodup_cons.mp hd).2 (fun g hg => hc g (List.mem_cons_of_mem _ hg)) with h|h
      · exact .inl (List.forall_mem_cons.mpr ⟨hbi.mpr (h b (by simp)),h⟩)
      exact .inr (List.forall_mem_cons.mpr ⟨fun he => h b (by simp) (hbi.mp he),h⟩)

/-- Three closed vertices covered by nontrivial paths force a whole triple. -/
theorem closedThree {ps : List (WalkList n)} (hs : card S = 3)
    (hi : IsCopy F ps) (hn : F.sum = n) (hh : ∀ k ∈ F, 2 ≤ k)
    (hc : ∀ e ∈ ps.flatMap pathEdges, meets S e → endsIn S e) : 3 ∈ F := by
  apply Classical.byContradiction
  intro hf
  have ha (qs : List (WalkList n)) (hq : ∀ p ∈ qs, p ∈ ps) : hits S qs.flatten % 2 = 0 := by
    induction qs with
    | nil => simp [hits]
    | cons p qs ih =>
      have hp := hq p (List.mem_cons_self ..)
      have hd := (List.pairwise_flatten.mp hi.2).1 _ hp
      have he : p.length ∈ F := by rw [← hi.1];exact List.mem_map_of_mem hp
      have hmin := hh p.length he
      have hne : p.length ≠ 3 := fun h => hf (h ▸ he)
      have ht := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
      rw [List.flatten_cons,hitsAppend]
      rcases pathClosed (S := S) p hd
        (fun e he => hc e (List.mem_flatMap.mpr ⟨p,hp,he⟩)) with h|h
      · have hmax := hitsBound hd S
        have hlen : hits S p = p.length := by
          unfold hits
          rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))]
        omega
      have hzero : hits S p = 0 := by
        unfold hits
        rw [List.filter_eq_nil_iff.mpr (by intro x hx; simp [h x hx])]
        rfl
      omega
  have ht := ha ps (fun _ h => h)
  have hlen : ps.flatten.length = n := by rw [List.length_flatten,hi.1,hn]
  have hm := hitsBound hi.2 S
  have ho := hitsBound hi.2 (outside S)
  have hsplit := hitsSplit S ps.flatten
  have hcard := cardOutside S
  omega

theorem triangleBarrier {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hn : F.sum = n) (hh : ∀ k ∈ F, 2 ≤ k) (h3 : 3 ∉ F) :
    avoids (tripleColor u v w) F := by
  rintro ⟨ps,hi,hd⟩
  let T := verts [u,v,w]
  have ha {g : Edge n} (h : incident g u ∨ incident g v ∨ incident g w) :
      ¬ endsIn (outside (verts [u,v,w])) g := by
    simp only [incident] at h
    simp only [endsIn,outside,verts,List.mem_cons,List.not_mem_nil]
    grind
  obtain ⟨a,ha',hav⟩ := covered_vertices hi hn hh v
  obtain ⟨b,hb',hbw⟩ := covered_vertices hi hn hh w
  have he : ∃ e ∈ ps.flatMap pathEdges, incident e v ∧ incident e w := by
    by_cases haw : incident a w
    · exact ⟨a,ha',hav,haw⟩
    by_cases hbv : incident b v
    · exact ⟨b,hb',hbv,hbw⟩
    have eq : a = b := injectList hd ha' hb' (by
      simp [tripleColor,ha (.inr (.inl hav)),ha (.inr (.inr hbw)),hav,hbw,haw,hbv])
    exact False.elim (haw (eq.symm ▸ hbw))
  obtain ⟨e,he,hev,hew⟩ := he
  have h1 : tripleColor u v w e = 1 := by simp [tripleColor,ha (.inr (.inl hev)),hev,hew]
  obtain ⟨f,hf,hfu⟩ := covered_vertices hi hn hh u
  have hne : f ≠ e := by intro h; subst f; unfold incident at hfu hev hew; grind
  have hvw' : incident f v ∨ incident f w := by
    by_cases h : incident f v ∨ incident f w
    · exact h
    exact False.elim (hne (injectList hd hf he (by
      rw [h1]
      simp [tripleColor,ha (.inl hfu),(not_or.mp h).1,(not_or.mp h).2])))
  have h0 : tripleColor u v w f = 0 := by
    have hboth : ¬(incident f v ∧ incident f w) := by unfold incident at *; grind
    simp [tripleColor,ha (.inl hfu),hboth,hvw']
  apply h3
  apply closedThree (S := T) (by exact (cardList (p := [u,v,w]) (by simp [huv,huw,hvw]))) hi hn hh
  intro g hg hhg
  have hm : incident g u ∨ incident g v ∨ incident g w := by
    simp only [T,meets,verts,List.mem_cons,List.not_mem_nil] at hhg
    unfold incident;grind
  have h01 : tripleColor u v w g = 0 ∨ tripleColor u v w g = 1 := by
    unfold tripleColor
    simp only [ha hm, ite_false]
    repeat' split
    all_goals simp
  rcases h01 with h|h
  · have eq := injectList hd hg hf (h.trans h0.symm)
    subst g
    simp only [T,endsIn,verts,List.mem_cons,List.not_mem_nil]
    unfold incident at hfu hvw'
    grind
  have eq := injectList hd hg he (h.trans h1.symm)
  subst g
  simp only [T,endsIn,verts,List.mem_cons,List.not_mem_nil]
  unfold incident at hev hew
  grind

theorem spanningBonus (h : IsMixed F) (h3 : 3 ∉ F) :
    chooseTwo (F.sum - 3) + 2 ≤ antiRamsey F.sum F := by
  have := h.sizes
  let u : Fin F.sum := ⟨0,by omega⟩
  let v : Fin F.sum := ⟨1,by omega⟩
  let w : Fin F.sum := ⟨2,by omega⟩
  have huv : u ≠ v := by simp [u,v]
  have huw : u ≠ w := by simp [u,w]
  have hvw : v ≠ w := by simp [v,w]
  rw [← triplePalette huv huw hvw]
  exact arWitness (triangleBarrier huv huw hvw rfl h.1 h3)

/-- Every lower bound of Theorem 1.1, including the spanning correction. -/
theorem classification_lower (n : Nat) (F : List Nat) (h : IsMixed F) (hn : F.sum ≤ n) :
    mixedValue n F ≤ antiRamsey n F := by
  have hcl := cliqueLowerMixed h hn
  unfold mixedValue
  dsimp only
  split
  · rename_i hb
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hb
    obtain ⟨h2,rfl⟩ := hb
    by_cases h3 : 3 ∈ F
    · simpa [h2,h3,Nat.sub_sub] using hcl
    simpa [h3] using spanningBonus h h3
  exact Nat.max_le.mpr ⟨hcl,hubLowerMixed h hn⟩

end
end MixedForest
