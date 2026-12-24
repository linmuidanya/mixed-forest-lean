import MixedForest.FirstOdd

/-! # Two spare rows against odd and even path blocks -/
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


theorem oddEnds (hm : 1 ≤ m) (hl : P.length=(2*m+1)) :
    ∃ a Q b, P=a::(Q++[b]) := by
  obtain ⟨a,T,rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < P.length by omega))
  have ht : T ≠ [] := by intro h;rw [h] at hl;simp at hl;omega
  obtain ⟨Q,hq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ht)
  exact ⟨a,Q,_,by rw [←hq]⟩

theorem shortOddHigh (hm : 1 ≤ m) (hm' : m ≤ 3)
    (hp : pathOn G S P) (hl : P.length=(2*m+1))
    (hx : S x) (hy : S y) (ho : x ∉ P) (ho' : y ∉ P) (hn : x ≠ y)
    (hh : m < hits (neighbors G x) P) (hf : ¬Packs G S [(2*m+1),2]) :
    hits (neighbors G x) P + hits (neighbors G y) P ≤ (2*m+1) := by
  apply Nat.le_of_not_gt
  intro hw
  have hlt : hits (neighbors G y) P≤m := by
    apply Nat.le_of_not_gt;intro h'
    exact hf (Packs.fromLong (doubleInsert hp hx hy ho ho' hn (by omega) (by omega))
      (by simp) (by simp [hl]))
  have hu := jointNoEnd hp hx hy ho ho' hn hl hw hf
  have hv := jointNoEnd hp hy hx ho' ho hn.symm hl (by omega) hf
  obtain ⟨a,Q,b,rfl⟩ := oddEnds hm hl
  have hQ : (a::(Q++[b])).getLast?=some b := by rw [List.getLast?_cons,List.getLast?_append];rfl
  have he : hits (neighbors G x) (a::(Q++[b])) = hits (neighbors G x) Q := by
    simp only [hitCons,hitSnoc,neighbors,hu.1 b hQ,hu.2 a rfl,ite_false,Nat.add_zero]
  have he' : hits (neighbors G y) (a::(Q++[b])) = hits (neighbors G y) Q := by
    simp only [hitCons,hitSnoc,neighbors,hv.1 b hQ,hv.2 a rfl,ite_false,Nat.add_zero]
  have hl' : Q.length+2=(2*m+1) := by simp at hl;omega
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


theorem oddTwoHits (hp : pathOn G S P) (hl : P.length=2*t+1)
    (hx : S x) (hy : S y) (ho : x∉P) (ho' : y∉P) (hn : x≠y)
    (hf : ¬Packs G S [2*t+1,2]) :
    card (into G (verts P) x)≤t ∨ card (into G (verts P) y)≤t := by
  have hh (z) := hitsInto (G:=G) (x:=z) (P:=P) (fun _ h => h)
  by_cases hi : card (into G (verts P) x)≤t
  · exact .inl hi
  right;apply Nat.le_of_not_gt;intro h
  exact hf (Packs.fromLong (doubleInsert hp hx hy ho ho' hn
    (by have := hh x;omega) (by have := hh y;omega)) (by simp) (by simp [hl]))

theorem shortOddJoint (hp : pathOn G S P) (hl : P.length=2*t+1)
    (hx : S x) (hy : S y) (ho : x∉P) (ho' : y∉P) (hn : x≠y)
    (hf : ¬Packs G S [2*t+1,2]) (ht : 1≤t) (ht' : t≤3) :
    card (into G (verts P) x)+card (into G (verts P) y)≤2*t+1 := by
  have := hitsInto (G:=G) (x:=x) (P:=P) (fun _ h => h)
  have := hitsInto (G:=G) (x:=y) (P:=P) (fun _ h => h)
  by_cases hh : t<hits (neighbors G x) P
  · have := shortOddHigh ht ht' hp hl hx hy ho ho' hn hh hf;omega
  by_cases hh' : t<hits (neighbors G y) P
  · have := shortOddHigh ht ht' hp hl hy hx ho' ho hn.symm hh' hf;omega
  omega


/-- A block that cannot absorb two spare vertices as a literal edge. -/
structure Stopped (G : Graph n) (W A : VSet n) (k : Nat) : Prop where
  apart' : apart W A
  full : Tiles G A [k]
  blocked : ¬Packs G (unionV W A) [k,2]

theorem Stopped.track (h : Stopped G W A k) (hk : 1≤k) :
    ∃ P, pathOn G (unionV W A) P ∧ P.length=k ∧ verts P=A := by
  obtain ⟨P,hp,hl,he⟩ := h.full.first hk
  exact ⟨P,pathWiden hp (fun _ hh => .inr hh),hl,he⟩

theorem Stopped.odd (h : Stopped G W A (2*t+1))
    (hx : W x) (hy : W y) (hne : x≠y) :
    (card (into G A x)≤t ∨ card (into G A y)≤t) ∧
    (1≤t → t≤3 → card (into G A x)+card (into G A y)≤2*t+1) := by
  obtain ⟨P,hp,hl,he⟩ := h.track (by omega)
  have hu : x∉P := fun hi => h.apart' _ hx (he ▸ hi : A x)
  have hv : y∉P := fun hi => h.apart' _ hy (he ▸ hi : A y)
  rw [←he]
  exact ⟨oddTwoHits hp hl (.inl hx) (.inl hy) hu hv hne h.blocked,
    shortOddJoint hp hl (.inl hx) (.inl hy) hu hv hne h.blocked⟩

def evenSpare (d : Nat) := if d=0 then [] else [2*d]

structure EvenStop (G : Graph n) (W A : VSet n) (d : Nat) : Prop where
  pieces : Tiles G A (evenSpare d)
  stop : 1≤d → Stopped G W A (2*d)

theorem EvenStop.even (h : EvenStop G W A d)
    (hx : W x) (hy : W y) (hne : x≠y) :
    (d<card (into G A x) → card (into G A y)<d) ∧
    (d≤4 → card (into G A x)+card (into G A y)≤2*d) := by
  by_cases hd : d=0
  · have ht := h.pieces.2
    simp [evenSpare,hd] at ht
    have hh (i) : card (into G A i)≤card A := cardMono fun _ hi => hi.1
    have := hh x;have := hh y;omega
  obtain ⟨P,hp,hl,he⟩ := (h.stop (by omega)).track (by omega)
  have hf := (h.stop (by omega)).blocked
  have hu : x∉P := fun hi => (h.stop (by omega)).apart' _ hx (he ▸ hi : A x)
  have hv : y∉P := fun hi => (h.stop (by omega)).apart' _ hy (he ▸ hi : A y)
  have h₁ := hitsInto (G:=G) (x:=x) (P:=P) (fun _ h => h)
  have h₂ := hitsInto (G:=G) (x:=y) (P:=P) (fun _ h => h)
  rw [he] at h₁ h₂
  constructor
  · intro hh
    have := boundedSecond hp hl (.inl hx) (.inl hy) hu hv hne (by omega) hf
    omega
  intro hh
  have := jointOrdinary (by omega) hh hp hl (.inl hx) (.inl hy) hu hv hne hf
  omega

theorem manyLowRows (h : ∀ x y, W x → W y → x≠y → card (into G A x)≤t ∨ card (into G A y)≤t) :
    ∃ U, inside U W ∧ card W≤card U+1 ∧ ∀ x, U x → card (into G A x)≤t := by
  by_cases he : ∃ x, W x ∧ t<card (into G A x)
  · obtain ⟨x,hx,hh⟩ := he
    exact ⟨without W x,fun _ h => h.1,by have := removeOneCard hx;omega,
      fun y hy => (h y x hy.1 hx hy.2).resolve_right (by omega)⟩
  exact ⟨W,fun _ h => h,by omega,fun x hx => Nat.le_of_not_gt fun hh => he ⟨x,hx,hh⟩⟩


theorem Stopped.jointRows (h : Stopped G W A (2*t+1)) (ht : 1≤t)
    (h' : EvenStop G W B d) (hw : 2≤card W)
    (h₂ : card W=2 → t≤3 ∧ d≤4) (h₃ : card W=3 → t≤3 ∨ d≤4) :
    ∃ x y, W x ∧ W y ∧ x≠y ∧
    card (into G A x)+card (into G A y)+card (into G B x)+card (into G B y)
      ≤ 2*t+2*d+(if card W=2 then 1 else 0) := by
  by_cases he : card W=2
  · obtain ⟨i,j,hi,hj,hn⟩ := twoVerts hw
    have := (h.odd hi hj hn).2 ht (h₂ he).1
    have := (h'.even hi hj hn).2 (h₂ he).2
    exact ⟨i,j,hi,hj,hn,by rw [ite_eq_left he];omega⟩
  obtain ⟨U,hu,hl,h₀⟩ := manyLowRows (G:=G) (A:=A) (W:=W) (t:=t)
    (fun _ _ hi hj hn => (h.odd hi hj hn).1)
  obtain ⟨i,j,hi,hj,hn⟩ := twoVerts (show 2≤card U by omega)
  by_cases hd : d≤4
  · have := h₀ _ hi;have := h₀ _ hj
    have := (h'.even (hu i hi) (hu j hj) hn).2 hd
    exact ⟨i,j,hu i hi,hu j hj,hn,by omega⟩
  by_cases hh : ∃ z, W z ∧ d<card (into G B z)
  · obtain ⟨z,hz,hv⟩ := hh
    have h₁ (y) (hy : without W z y) := (h'.even hz hy.1 hy.2.symm).1 hv
    by_cases hw' : card W=3
    · obtain ⟨u,v,h₄,h₅,h₆⟩ := twoVerts (show 2≤card (without W z) by have := removeOneCard hz;omega)
      have := h₁ _ h₄;have := h₁ _ h₅
      have := (h.odd h₄.1 h₅.1 h₆).2 ht ((h₃ hw').resolve_right hd)
      exact ⟨u,v,h₄.1,h₅.1,h₆,by omega⟩
    have ht' : 2≤card (without U z) := by
      by_cases hz : U z
      · have := removeOneCard hz;omega
      rw [show without U z=U by funext y;apply propext;unfold without;grind];omega
    obtain ⟨u,v,h₄,h₅,h₆⟩ := twoVerts ht'
    have := h₁ u ⟨hu _ h₄.1,h₄.2⟩;have := h₁ v ⟨hu _ h₅.1,h₅.2⟩
    have := h₀ _ h₄.1;have := h₀ _ h₅.1
    exact ⟨u,v,hu _ h₄.1,hu _ h₅.1,h₆,by omega⟩
  have h₁ (z) (hz : W z) : card (into G B z)≤d := Nat.le_of_not_gt fun h => hh ⟨_,hz,h⟩
  have := h₁ _ (hu i hi);have := h₁ _ (hu j hj)
  have := h₀ _ hi;have := h₀ _ hj
  exact ⟨i,j,hu i hi,hu j hj,hn,by omega⟩

end
end MixedForest
