import MixedForest.FreeOdd

/-! # Reserving a second hub when an entrance is exceptional -/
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

def Armed (G : Graph n) (B U W X : VSet n) : Prop :=
  (∀ i j,B i → B j → U i → U j → i=j) ∧
  (∀ i,B i → U i → 0<card X → HasMate G W X i)

theorem splitMate (h : Armed G B U W X) (hk : k≤card X) :
    ∃ Y,inside Y X ∧ card Y=k ∧ Armed G B U W Y := by
  by_cases he : 0<k ∧ ∃ i,B i ∧ U i
  · obtain ⟨hk',x,hx,hx'⟩ := he
    obtain ⟨j,hj,hr⟩ := h.2 x hx hx' (by omega)
    obtain ⟨Y,hy,ht,ha⟩ := takePrescribed hj hk' hk
    refine ⟨Y,hy,ht,h.1,?_⟩
    intro i hi he _
    rw [h.1 i x hi hx he hx']
    exact ⟨j,ha,hr⟩
  obtain ⟨Y,hy,ht⟩ := smallerSet hk
  exact ⟨Y,hy,ht,h.1,fun i hi he' ho => False.elim (he ⟨by omega,i,hi,he'⟩)⟩

theorem splitArmed (h : Armed G (plusRoot B x) U W X) (hx : ¬B x)
    (hm : card X=d+m) :
    ∃ Y V L I, inside Y X ∧ inside V X ∧ apart Y V ∧ card Y=d ∧ card V=m ∧
      inside L W ∧ inside I W ∧ apart L I ∧
      (U x → 0<card Y → HasMate G L Y x) ∧ Armed G B U I V := by
  by_cases he : U x
  · obtain ⟨Y,hy,hd,hp⟩ := splitMate h (show d≤card X by omega)
    have ho (j) (hj : B j) (hu : U j) : False :=
      hx ((h.1 j x (.inr hj) (.inl rfl) hu he) ▸ hj)
    exact ⟨Y,diffV X Y,W,emptyRows n,hy,diff_in _ _,fun _ h h' => h'.2 h,hd,
      by have :=cardSubtract hy;omega,fun _ h => h,fun _ h => False.elim h,fun _ _ h => h,
      hp.2 _ (.inl rfl),fun _ _ hi _ hu => (ho _ hi hu).elim,
      fun _ hi hu => (ho _ hi hu).elim⟩
  have hb : Armed G B U W X :=
    ⟨fun i j hi hj => h.1 i j (.inr hi) (.inr hj),fun i hi => h.2 _ (.inr hi)⟩
  obtain ⟨V,hv,hk,hv'⟩ := splitMate hb (show m≤card X by omega)
  exact ⟨diffV X V,V,emptyRows n,W,diff_in _ _,hv,fun _ h => h.2,
    by have :=cardSubtract hv;omega,hk,fun _ h => False.elim h,fun _ h => h,
    fun _ h => False.elim h,fun hx => False.elim (he hx),hv'⟩

/-- Each step adds one genuine initial path P and its prescribed first
hub x. d counts the still unassigned hubs of that same component. -/
inductive Ramps (G : Graph n) : VSet n → VSet n → List Nat → Nat → Prop where
  | done {K : VSet n} {F : List Nat} : Packs G K F → Ramps G K (emptyRows n) F 0
  | next {K L B : VSet n} {x y : Fin n} {P : WalkList n} {F : List Nat} {m : Nat}
      (d : Nat) : Ramps G K B F m → pathOn G L P → P.getLast?=some y → adj G y x →
      ¬B x → apart L K → Ramps G (unionV L K) (plusRoot B x) ((P.length+2*(d+1))::F) (d+m)

theorem Ramps.fill (h : Ramps G K B F m) (ha : apart A S)
    (hk : apart K (unionV A S)) (hb : inside B A) (hx : inside X A)
    (hd : apart B X) (hu : apart X U) (hm : card X=m)
    (hz : apart Z A) (ht : card B≤card Z) (hw : Armed G B U W X) :
    Planned G A S U W (unionV Z (unionV B X)) K F (card B+m) 0 := by
  induction h generalizing X Z W with
  | done hp => rw [emptyRowsCard];exact .real hp
  | @next K L B x y P F m d h hp hq hxy he h₀ ih =>
    have h₁ := rootedCard he
    obtain ⟨z,hz'⟩ := cardPos (S:=Z) (by omega)
    obtain ⟨Y,V,R₁,R₂,hy,hv,hYV,hd',hm',hr₁,hr₂,hrr,h₃,h₄⟩ := splitArmed hw he hm
    have hn : apart Y U := fun _ h => hu _ (hy _ h)
    obtain ⟨Q,hQ,hQY,h₅⟩ := wiredTail hn h₃
    have hxb := hb x (.inl rfl)
    have hQQ : ∀ i,i∈Q ↔ Y i := by intro i;change verts Q i↔Y i;rw [hQY]
    have hdQ : (x::Q).Nodup := List.nodup_cons.mpr
      ⟨fun h => hd _ (.inl rfl) (hy _ ((hQQ _).mp h)),hQ⟩
    have hiQ : inside (verts (x::Q)) A := by
      intro i hi;rcases List.mem_cons.mp hi with rfl|hi
      · exact hxb
      exact hx _ (hy _ ((hQQ _).mp hi))
    have hl := plannedEven ha hdQ hiQ (hz z hz') h₅ hp (fun _ h => hk _ (.inl h))
      (fun _ => ⟨_,_,hq,rfl,hxy⟩)
    have hr := ih (X:=V) (Z:=without Z z) (fun _ h => hk _ (.inr h))
      (fun i h => hb _ (.inr h)) (fun i h => hx _ (hv _ h))
      (fun i h h' => hd i (.inr h) (hv _ h')) (fun _ h => hu _ (hv _ h)) hm'
      (fun _ h => hz _ h.1) (by have := removeOneCard hz';omega) h₄
    have hh : apart (verts (z::x::Q)) (unionV (without Z z) (unionV B V)) := by
      have hb' : inside B A := fun i h => hb _ (.inr h)
      have hnv : ¬V x := fun h => hd _ (.inl rfl) (hv _ h)
      have hzB : ¬B z := fun h => hz z hz' (hb' _ h)
      have hzV : ¬V z := fun h => hz z hz' (hx _ (hv _ h))
      have hzX : ¬Z x := fun h => hz _ h hxb
      have hyB (i) (hi : Y i) : ¬Z i ∧ ¬B i ∧ ¬V i :=
        ⟨fun h => hz _ h (hx _ (hy _ hi)),fun h => hd i (.inr h) (hy _ hi),hYV _ hi⟩
      simp only [apart,verts,List.mem_cons,unionV,without,hQQ];grind
    have hlen := cardList hQ;rw [hQY,hd'] at hlen
    rw [List.length_cons,←hlen] at hl
    have hlr := Planned.append ha hl hr hrr hh h₀ hk
    rw [List.singleton_append,Nat.zero_add,
      show d+1+(card B+m)=card (plusRoot B x)+(d+m) by omega] at hlr
    apply hlr.change (fun i h => h.elim (hr₁ i) (hr₂ i))
    simp only [inside,unionV,verts,List.mem_cons,plusRoot,without,hQQ]
    unfold inside at hy hv;grind

end
end MixedForest
