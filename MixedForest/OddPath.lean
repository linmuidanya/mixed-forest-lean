import MixedForest.FreshParts

/-! # Odd path threshold in arbitrary host colorings -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}

variable {s l r v₀ d E K : Nat}

theorem affineCliqueMono (ha : j ≤ r) (hb : r ≤ k) (hc : k ≤ n) :
    chooseTwo r + j*(n-r) ≤ chooseTwo k + j*(n-k) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    let k := r+a
    have ht := ih (by omega) (by omega)
    have he : n-k = n-(k+1)+1 := by omega
    change _ ≤ chooseTwo k + j*(n-k) at ht
    rw [he,Nat.mul_succ] at ht
    rw [show r+(a+1)=k+1 by omega,nextChoose]
    omega

theorem oddRowBound (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ K) : s*n < 2*K := by
  have h1 := splitExact (n:=n) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at h1
  have h2 := twiceChoose s
  have h3 : splitValue n (s-1)+2 ≤ K := Nat.le_trans (Nat.le_max_right _ _) hk
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 2+a-1=a+1 by omega] at h1 h3
  have := Nat.mul_le_mul_left a hn
  grind

theorem oddPartCap (hs : 3 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ K) (hl : s+1 ≤ l) (hu : l ≤ 2*s-1)
    (hv : l ≤ v₀) (hv' : v₀ ≤ n)
    (hx : 2*K ≤ 2*E + max 2 (2*s-l)*(n-v₀))
    (hr : r+j=l) (hj : j ≤ (l-1)/2) (hsmall : r ≤ 2*s-2)
    (he : E ≤ chooseTwo r + j*(v₀-r)) : False := by
  let d := max 2 (max j ((2*s-l+1)/2))
  have hd : 2 ≤ d ∧ d ≤ s-1 ∧ j ≤ d ∧ max 2 (2*s-l) ≤ 2*d ∧ d ≤ r ∧ r ≤ 2*s-d := by
    unfold d;omega
  have h1 := oddIndex hs hd.1 (r:=2*s-d) (by omega) (by omega) hn hk
  have h2 := affineCliqueMono (j:=d) (r:=r) (k:=2*s-d) (n:=n) (by omega) (by omega) (by omega)
  have h3 := Nat.mul_le_mul_right (n-v₀) hd.2.2.2.1
  rw [Nat.mul_assoc] at h3
  have h4 := Nat.mul_le_mul_right (v₀-r) hd.2.2.1
  rw [show n-r=v₀-r+(n-v₀) by omega,Nat.mul_add] at h2
  omega

theorem oddShortParts (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ UsesColors c) (hr : rainbow c G)
    (hc : connected G S) (hl : s+1 ≤ l) (hu : l ≤ 2*s-1)
    (hp : hasPath G S l) (hf : ¬hasPath G S (l+1))
    (hx : 2*UsesColors c ≤ 2*countIn G S+max 2 (2*s-l)*(n-card S)) :
    HasRainbowCopy c [2*s+1] := by
  have hv : l ≤ card S := by
    obtain ⟨Q,hq,rfl⟩ := hp
    rw [← cardList hq.2.1]
    exact cardMono hq.2.2.1
  have hv' := cardLe S
  have he := countCap G S
  by_cases h : s=2
  · subst s
    have hl' : splitValue n 1+2 ≤ UsesColors c := Nat.le_trans (Nat.le_max_right _ _) hk
    have ht := splitExact (b:=1) (n:=n) (by omega)
    rw [show chooseTwo (1+1) = 1 by decide] at ht
    have : countIn G S ≤ card S := by
      rw [show l=3 by omega] at hp hf
      by_cases h' : card S=3
      · rw [h',show chooseTwo 3=3 by decide] at he
        omega
      have := (longestThreeStar hc (by omega) hp hf).2
      omega
    rw [show max 2 (2*2-l)=2 by omega] at hx
    omega
  by_cases hlv : card S=l
  · by_cases hl' : l=2*s-1
    · obtain ⟨R,hR,hsub⟩ := extendRainbow hr
      have hle : countIn G S ≤ countIn R S := sizeMono fun e h => ⟨hsub e h.1,h.2⟩
      rw [show max 2 (2*s-l)=2 by omega] at hx
      exact oddFirst hR (by omega) hn hk (S:=S) (by omega) (by omega)
    exact (oddPartCap (by omega) hn hk hl hu hv hv' hx (j:=0) (r:=card S)
      (by omega) (by omega) (by omega) (by simpa using he)).elim
  have hbound := connectedPathBound hc (by omega) (by omega) hf
  have haux : ∀ a : Nat, 1 ≤ a → a ≤ (l-1)/2 → countIn G S ≤ EvenForest.h (card S) l a → False := by
    intro a ha hb he'
    unfold EvenForest.h at he'
    rw [show card S+a-l=card S-(l-a) by omega] at he'
    exact oddPartCap (by omega) hn hk hl hu hv hv' hx (r:=l-a) (j:=a)
      (by omega) (by omega) (by omega) he'
  by_cases h1 : countIn G S ≤ EvenForest.h (card S) l 1
  · exact (haux 1 (by omega) (by omega) h1).elim
  exact (haux ((l-1)/2) (by omega) (Nat.le_refl _) (by omega)).elim

/-- The upper estimate for a single odd path, obtained here without
assuming the anti-Ramsey classification for odd forests. -/
theorem oddPathForces (hs : 2 ≤ s) (hn : 2*s+1 ≤ n)
    (hk : oddTarget s n ≤ UsesColors c) : HasRainbowCopy c [2*s+1] := by
  by_cases hc : connectedRep c
  · exact oddConnected hs hn hk hc
  apply Classical.byContradiction
  intro hf
  obtain ⟨𝒯,G,hi,_,hp,_⟩ := badPartition (by omega) hc
  obtain ⟨l,S,hS,⟨P,hP,hl⟩,hmax⟩ := partsLongest (by omega) hi
  obtain ⟨A,hA,Q,hQ,hL⟩ := partsLong (by omega) hs hi (by omega) (oddRowBound hs hn hk)
  have hl' : s+1 ≤ l := by have := hmax A hA Q hQ;omega
  have hjoin : ∀ B ∈ 𝒯, B ≠ S → ∀ W, pathOn G B W → l + W.length ≤ 2*s := by
    intro B hB he W hw
    obtain ⟨R,hr,_,hpath⟩ := freshJoin hi hS hB he.symm hP hw
    exact Nat.le_of_not_gt fun h => hf (repCopy hr (copyPath
      (pathLengthDown hpath (by omega) (by rw [List.length_append,hl];omega))))
  obtain ⟨B,hB⟩ := List.exists_mem_of_length_pos (l := 𝒯.erase S)
    (by rw [List.length_erase_of_mem hS];omega)
  obtain ⟨hne,hB⟩ := hi.1.1.mem_erase_iff.mp hB
  obtain ⟨x,hx⟩ := hi.1.2.1 _ hB
  have hu := hjoin B hB hne _ (pathSingleton G hx)
  rw [List.length_singleton] at hu
  apply hf
  refine oddShortParts hs hn hk hi.2.1 (hi.2.2.1 S hS) hl' (by omega)
    ⟨P,hP,hl⟩ ?_ (partsLeft hi hS (by omega) ?_)
  · rintro ⟨Q',hq,he⟩
    have := hmax S hS Q' hq
    omega
  intro B hB he
  exact pathPartEG (by omega) (hi.2.2.1 B hB) (fun W hw => by have := hjoin B hB he W hw;omega)

theorem oddPathUpper (hs : 2 ≤ s) (hn : 2*s+1 ≤ n) :
    antiRamsey n [2*s+1] ≤ max (chooseTwo (2*s-1)+1) (splitValue n (s-1)+1) := by
  apply arBound.mpr
  intro c h
  exact Nat.le_of_not_gt (fun h' => h (oddPathForces hs hn (by unfold oddTarget;omega)))

end
end MixedForest
