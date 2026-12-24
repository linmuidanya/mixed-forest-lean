import MixedForest.RowInsert

/-! # The first nonspanning host with an ordinary even path -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q V : WalkList n}

theorem sparseThird (A : VSet n) (P : WalkList n)
    (h1 : ∀ U V a b, P=U++a::b::V → A a → ¬A b)
    (h2 : ∀ U V a b d, P=U++a::b::d::V → A a → ¬A d) :
    3*hits A P ≤ P.length+2 := by
  generalize he : P.length = l
  induction l using Nat.strongRecOn generalizing P with
  | ind l ih =>
  rcases P with _ | ⟨a,_ | ⟨b,_ | ⟨d,Q⟩⟩⟩
  · simp at he;simp [hits,←he]
  · rw [←he,hitCons];simp [hits];split <;> omega
  · have ha := h1 [] [] a b rfl
    rw [←he,hitCons,hitCons]
    simp [hits]
    grind
  have hh := ih Q.length (by rw [←he];simp;omega) Q
    (fun U V x y h => h1 (a::b::d::U) V x y (by rw [h];rfl))
    (fun U V x y z h => h2 (a::b::d::U) V x y z (by rw [h];rfl))
    rfl
  have ha := h1 [] (d::Q) a b rfl
  have hb := h1 [a] Q b d rfl
  have hc := h2 [] Q a b d rfl
  rw [←he,hitCons,hitCons,hitCons,List.length_cons,List.length_cons,List.length_cons]
  grind


theorem middleSupport (hm : 1 ≤ m) (hl : P.length=2*m) :
    ∃ a Q b, P=a::(Q++[b]) := by
  obtain ⟨a,T,rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < P.length by omega))
  have ht : T ≠ [] := by intro h;rw [h] at hl;simp at hl;omega
  obtain ⟨Q,hq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ht)
  exact ⟨a,Q,_,by rw [←hq]⟩

theorem jointOrdinaryOriented (hm : 1 ≤ m) (hm' : m ≤ 4)
    (hp : pathOn G S P) (hl : P.length=2*m)
    (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y ∉ P) (hn : x ≠ y)
    (hh : m < hits (neighbors G x) P) (hf : ¬Packs G S [2*m,2]) :
    hits (neighbors G x) P + hits (neighbors G y) P ≤ 2*m := by
  apply Nat.le_of_not_gt
  intro hw
  have hlt := boundedSecond hp hl hx hy ho ho' hn hh hf
  have hu := jointNoEnd hp hx hy ho ho' hn hl hw hf
  have hv := jointNoEnd hp hy hx ho' ho hn.symm hl (by omega) hf
  obtain ⟨a,Q,b,rfl⟩ := middleSupport hm hl
  have hQ : (a::(Q++[b])).getLast?=some b := by rw [List.getLast?_cons,List.getLast?_append];rfl
  have he : hits (neighbors G x) (a::(Q++[b])) = hits (neighbors G x) Q := by
    simp only [hitCons,hitSnoc,neighbors,hu.1 b hQ,hu.2 a rfl,ite_false,Nat.add_zero]
  have he' : hits (neighbors G y) (a::(Q++[b])) = hits (neighbors G y) Q := by
    simp only [hitCons,hitSnoc,neighbors,hv.1 b hQ,hv.2 a rfl,ite_false,Nat.add_zero]
  have hl' : Q.length+2=2*m := by simp at hl;omega
  have hcap : hits (neighbors G x) Q ≤ Q.length := List.length_filter_le _ _
  have hfull : ∀ z ∈ Q, adj G x z := by
    have ht : hits (neighbors G x) Q = Q.length := by omega
    exact fun z hz => of_decide_eq_true (List.length_filter_eq_length_iff.mp ht z hz)
  have ha : ∀ U V c d, Q=U++c::d::V → neighbors G y c → ¬neighbors G y d := by
    intro U V i j e hi hj
    subst Q
    simp only [List.append_assoc,List.cons_append] at hp ho ho' hl hh
    change m < hits (neighbors G x) ((a::U)++i::j::(V++[b])) at hh
    exact heavyNoAdjacent (P:=a::U) (Q:=V++[b]) hp hx hy ho ho' hn hl (by omega) hf hi hj
  have hb : ∀ U V c d e, Q=U++c::d::e::V → neighbors G y c → ¬neighbors G y e := by
    intro U V i j k e hi hk
    subst Q
    simp only [List.append_assoc,List.cons_append] at hp ho ho' hl
    exact blockedTwoGap (P:=a::U) (Q:=V++[b]) hp hx hy ho ho' hn hl hf hi hk
      (hfull j (by simp))
  have := sparseThird _ _ ha hb
  omega

theorem jointOrdinary (hm : 1 ≤ m) (hm' : m ≤ 4)
    (hp : pathOn G S P) (hl : P.length=2*m)
    (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y ∉ P) (hn : x ≠ y)
    (hf : ¬Packs G S [2*m,2]) :
    hits (neighbors G x) P + hits (neighbors G y) P ≤ 2*m := by
  by_cases h : m < hits (neighbors G x) P
  · exact jointOrdinaryOriented hm hm' hp hl hx hy ho ho' hn h hf
  by_cases h' : m < hits (neighbors G y) P
  · rw [Nat.add_comm]
    exact jointOrdinaryOriented hm hm' hp hl hy hx ho' ho hn.symm h' hf
  omega


theorem ordinaryPairLow (hm : 1 ≤ m) (hp : pathOn G S P) (hl : P.length=2*m)
    (hf : ¬Packs G S [2*m,2]) (hw : inside W S) (hwo : apart W (verts P))
    (hz : 2 ≤ card W) (hmin : card W = 2 → m ≤ 4) :
    ∃ x y, W x ∧ W y ∧ x ≠ y ∧ hits (neighbors G x) P + hits (neighbors G y) P ≤ 2*m := by
  by_cases ht : card W=2
  · obtain ⟨x,y,hx,hy,hn⟩ := twoVerts hz
    exact ⟨x,y,hx,hy,hn,jointOrdinary hm (hmin ht) hp hl
      (hw _ hx) (hw _ hy) (hwo _ hx) (hwo _ hy) hn hf⟩
  by_cases he : ∃ z, W z ∧ m < hits (neighbors G z) P
  · obtain ⟨z,hz',hh⟩ := he
    have hc := removeOneCard hz'
    obtain ⟨x,y,hx,hy,hn⟩ := twoVerts (A:=without W z) (by omega)
    have h1 := boundedSecond hp hl (hw _ hz') (hw _ hx.1) (hwo _ hz') (hwo _ hx.1) hx.2.symm hh hf
    have h2 := boundedSecond hp hl (hw _ hz') (hw _ hy.1) (hwo _ hz') (hwo _ hy.1) hy.2.symm hh hf
    exact ⟨x,y,hx.1,hy.1,hn,by omega⟩
  obtain ⟨x,y,hx,hy,hn⟩ := twoVerts hz
  have h1 : hits (neighbors G x) P ≤ m := Nat.le_of_not_gt fun h => he ⟨x,hx,h⟩
  have h2 : hits (neighbors G y) P ≤ m := Nat.le_of_not_gt fun h => he ⟨y,hy,h⟩
  exact ⟨x,y,hx,hy,hn,by omega⟩

end
end MixedForest
