import MixedForest.OuterSeed

/-! # The two genuine exterior starts for one odd path -/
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


theorem NoPairCase.threeOrders (h : NoPairCase c F 1 b 0) :
    ∃ k m d, 2≤k ∧ 1≤m ∧ 1≤d ∧ b=k+m+d ∧
      contained F [2*k+1,2*m+2,2*d+2] := by
  have hl := h.flag
  unfold soleExtra at hl
  have hr : 2≤evenCount F := by
    have := count_even_pos.mpr h.mixed.2.2;split at hl <;> omega
  obtain ⟨E,O,hp,he,ho,hS,hO,_⟩ := splitParity F
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (hO.trans h.odds)
  have ht := List.Perm.trans hp List.perm_append_comm
  change F.Perm (i::E) at ht
  have hl' := ht.length_eq
  rw [List.length_cons] at hl'
  have hz := h.odds
  have := count_components F
  have h₂ : 2≤E.length := by omega
  obtain ⟨a,b',L,rfl⟩ : ∃ a b' L,E=a::b'::L := by
    cases E with
    | nil => simp at h₂
    | cons i E =>
      cases E with
      | nil => simp at h₂
      | cons j E => exact ⟨i,j,E,rfl⟩
  have ha := h.sizes _ (ht.mem_iff.mpr (show a∈_ by simp))
  have hb := h.sizes _ (ht.mem_iff.mpr (show b'∈_ by simp))
  have hi := h.sizes _ (ht.mem_iff.mpr (show i∈_ by simp))
  have h₄ := he a (by simp)
  have h₅ := ho i (by simp)
  let e := (b'::L).sum
  have h₆ : e=b'+L.sum := rfl
  have hn : F.sum=i+(a+e) := perm_total ht
  rw [List.sum_cons] at hS
  change a+e=_ at hS
  have hlen := h.params
  refine ⟨i/2,a/2-1,e/2-1,by omega,by omega,by omega,by omega,?_⟩
  rw [show 2*(i/2)+1=i by omega,show 2*(a/2-1)+2=a by omega,show 2*(e/2-1)+2=e by omega]
  simpa [e] using cutGroups [[i],[a],b'::L] (F:=F) (by simpa using ht)

theorem keepFull (G : Graph n) (ha : apart A B) (hd : holes G A B≤k)
    (hs : card B≥card A+1+k+t) (hl : card L≤t) :
    ∃ V, fullCut G A V ∧ card A+1≤card V ∧ apart L V := by
  obtain ⟨U,hU,h,hu⟩ := rowsBound G ha hd
  have := cardAfter U L
  exact ⟨diffV U L,h.small (fun _ h => h) (diff_in _ _),by omega,cutApart _ _⟩

theorem twoStartOptions (ha : apart A B) (hh : holes G A B≤3) (hm : 4≤card A)
    (hp : pathOn G B P) (hl : P.length=2) :
    ∃ Q x, P.Perm Q ∧ pathOn G (allV n) Q ∧ Q.getLast?=some x ∧ 2≤card (into G A x) := by
  obtain ⟨i,j,rfl⟩ : ∃ i j,P=[i,j] := by
    cases P with
    | nil => simp at hl
    | cons i P =>
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show P.length=1 by simpa using hl)
      exact ⟨i,j,rfl⟩
  have hi := hp.2.2.1 i (by simp [verts])
  have hj := hp.2.2.1 j (by simp [verts])
  have hn : i≠j := by simpa using hp.2.1
  have hb : apart B A := fun _ h h' => ha _ h' h
  have ht := holesStep G hb hi
  have hu := holesBound G (show apart (without B i) A from fun _ h => hb _ h.1)
    (show without B i j from ⟨hj,hn.symm⟩)
  rw [holesFlip] at hh
  have h := pathWiden hp (show inside B (allV n) from fun _ _ => trivial)
  by_cases he : 2≤card (into G A j)
  · exact ⟨_,j,.refl _,h,rfl,he⟩
  exact ⟨_,i,(List.reverse_perm _).symm,pathReverse h,rfl,by omega⟩

theorem pairStartsPack (hp : Packs G B [2,2]) (ha : apart A B) (hh : holes G A B≤3)
    (hm : 4≤card A) (hB : card A+8≤card B)
    (h₀ : card A=k+m+d) (h₁ : 1≤m) (h₂ : 1≤d) :
    Packs G (allV n) [2*k+1,2*m+2,2*d+2] := by
  obtain ⟨ps,⟨hL,hd⟩,hi,hg⟩ := hp
  rcases ps with _|⟨P,_|⟨Q,_|⟨_,_⟩⟩⟩ <;> simp at hL
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd hi
  have hP : pathOn G B P := ⟨List.ne_nil_of_length_pos (by omega),
    (List.nodup_append.mp hd).1,fun _ hv => hi _ (List.mem_append_left _ hv),hg _ (by simp)⟩
  have hQ : pathOn G B Q := ⟨List.ne_nil_of_length_pos (by omega),
    (List.nodup_append.mp hd).2.1,fun _ hv => hi _ (List.mem_append_right _ hv),hg _ (by simp)⟩
  obtain ⟨P',u,hp,hP',hu,ha'⟩ := twoStartOptions ha hh hm hP hL.1
  obtain ⟨Q',v,hq,hQ',hv,hb'⟩ := twoStartOptions ha hh hm hQ hL.2
  obtain ⟨x,y,hx,hy,hne⟩ := distinctTwo (A:=into G A u) (B:=into G A v)
    (by omega) (by omega) (by omega)
  obtain ⟨V,hf,hw,hs⟩ := keepFull G ha hh (t:=4) (by omega)
    (show card (verts (P++Q))≤4 by rw [cardList hd,List.length_append];omega)
  have hd' : apart (verts (P++Q)) (unionV A V) :=
    fun _ hi' h => h.elim (fun h => ha _ h (hi _ hi')) (hs _ hi')
  have h₃ : apart (verts P') (unionV A V) :=
    fun _ h => hd' _ (List.mem_append_left _ (hp.mem_iff.mpr h))
  have h₄ : apart (verts Q') (unionV A V) :=
    fun _ h => hd' _ (List.mem_append_right _ (hq.mem_iff.mpr h))
  have h₅ : apart (verts P') (verts Q') := by
    rw [←permSupport hp,←permSupport hq];exact splitDifferent hd
  have h := doublePrefix hf h₀ hw h₁ h₂ hP' hQ' h₃ h₄ h₅ hu hv hx.2 hy.2 hx.1 hy.1 hne
  rwa [←hp.length_eq,←hq.length_eq,hL.1,hL.2,Nat.add_comm 2 (2*m),Nat.add_comm 2 (2*d)] at h


theorem fourStartPack (hp : Packs G B [4]) (ha : apart A B) (hh : holes G A B≤1)
    (hm : 2≤card A) (hB : card A+6≤card B)
    (h₀ : card A=k+m) :
    Packs G (allV n) [2*k+1,2*m+4] := by
  obtain ⟨ps,⟨hL,hd⟩,hi,hg⟩ := hp
  rcases ps with _|⟨P,_|⟨_,_⟩⟩ <;> simp at hL
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hd hi
  have hP : pathOn G B P := ⟨List.ne_nil_of_length_pos (by omega),hd,hi,hg _ (by simp)⟩
  obtain ⟨V,hf,hw,hs⟩ := keepFull G ha hh (t:=4) (by omega)
    (show card (verts P)≤4 by rw [cardList hd,hL];omega)
  have hv := List.getLast?_eq_some_getLast hP.1
  have hB' : B (P.getLast hP.1) := hi _ (List.mem_reverse.mp (headMember (List.head?_reverse.trans hv)))
  have ht := holesBound G (show apart B A from fun _ h h' => ha _ h' h) hB'
  rw [holesFlip G B A] at ht
  obtain ⟨x,hx,he⟩ := cardPos (show 0<card (into G A (P.getLast hP.1)) by omega)
  have hd' : apart (verts P) (unionV A V) :=
    fun _ hi' h => h.elim (fun h => ha _ h (hi _ hi')) (hs _ hi')
  have h := seedSupports hf h₀ hw (pathWiden hP (fun _ _ => trivial)) hd' hv he hx
  rwa [hL,Nat.add_comm 4 (2*m)] at h

theorem holesWiden (h : subgraph G H) (A B : VSet n) :
    holes H A B≤holes G A B := by
  have he : subgraph (bipart G A B) (bipart H A B) := fun e he => ⟨h e he.1,he.2⟩
  have := monoSize he
  unfold holes contacts;omega

theorem NoPairCase.thin (h : NoPairCase c F 1 b η)
    (hr : rainbow c G) (ha : card A=b)
    (hh : holes G A (outside A)+2*η≤2) (hs : F.sum+1≤n) (hs' : η=0 → F.sum+3≤n) :
    False := by
  obtain ⟨R,hR,hi⟩ := extendRainbow hr
  have hd := holesWiden hi A (outside A)
  have hu := cardOutside A
  obtain ⟨_,hb,he,hN,_⟩ := h.params
  have hA : apart A (outside A) := fun _ h h' => h' h
  have hk := paletteOffHubs hR ha (k:=2+η) (by have := h.palette;omega)
  rcases he with hη|⟨hη,hb'⟩
  · subst η
    obtain ⟨k,m,hp,h₀,h₁,h₂,h₃,h₄⟩ := h.twoOrders
    obtain ⟨H,hH,ht,hh'⟩ := exteriorStart hR.1 hA (J:=[4])
      (Nat.lt_of_le_of_lt (shortFour (by omega)) (by omega))
    have hQ := fourStartPack ht hA (by omega) (by omega) (by omega)
      (k:=k/2) (m:=m/2-2) (by omega)
    rw [show 2*(k/2)+1=k by omega,show 2*(m/2-2)+4=m by omega] at hQ
    exact h.avoids ((hQ.perm hp.symm).rainbowCopy hH)
  subst η
  obtain ⟨k,m,d,_,hm,hd',ht,hF⟩ := h.threeOrders
  have hl : antiRamsey (card (outside A)) [2,2]=1 := by
    have := antiRamsey_matching (card (outside A)) 2 (by decide) (by omega)
    simpa [matchingValue,show card (outside A)≠4 by omega] using this
  obtain ⟨H,hH,hp,hh'⟩ := exteriorStart hR.1 hA (J:=[2,2]) (by omega)
  have hQ := pairStartsPack hp hA (by omega) (by omega) (by omega) (ha.trans ht) hm hd'
  exact h.avoids (rainbowContain hF (hQ.rainbowCopy hH))

end
end MixedForest
