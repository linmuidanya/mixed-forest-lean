import MixedForest.DegreeTrial

/-! # Counting the high vertices after the triangle test -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {N D d l : Nat}

theorem denseTrace (hs : 2 ≤ card S)
    (he : chooseTwo (card S)+2 ≤ countIn G S+card S) :
    hasPath G S (card S) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,_,_,h1,h2,_,h3⟩ := pathIndex hs h
  have h4 := twiceChoose (card S)
  have h5 := twiceChoose (card S-i)
  have h6 := congrArg (·*card S) (show card S-i+i=card S by omega)
  have h7 := congrArg (·*(card S-i)) (show card S-i+i=card S by omega)
  have h8 := congrArg (·*i) (show card S-i+i=card S by omega)
  have h9 := congrArg (·*i) (show i-1+1=i by omega)
  by_cases ht : i=1
  · subst i
    have hh := nextChoose (card S-1)
    rw [show card S-1+1=card S by omega] at hh
    omega
  have h10 := Nat.mul_le_mul_left (i-1) (show 3*i+2 ≤ 2*card S by omega)
  have h11 := congrArg (·*card S) (show i-1+1=i by omega)
  grind

theorem twoColorTriple (ht : 2 ≤ palette c S) :
    ∃ x y z, S x ∧ S y ∧ S z ∧ [x,y,z].Nodup ∧ col c x y ≠ col c y z := by
  apply Classical.byContradiction
  intro hn
  have he : ∀ x y z, S x → S y → S z → x ≠ y → y ≠ z → col c x y=col c y z := by
    intro x y z hx hy hz hxy hyz
    by_cases h : x=z
    · subst z; exact colSym c _ _
    exact Classical.byContradiction fun h' => hn ⟨x,y,z,hx,hy,hz,by simp [hxy,hyz,h],h'⟩
  have hsize := palMax c S
  have hc : 2 ≤ card S := by
    apply Nat.le_of_not_gt
    intro h
    have h1 := chooseMonotone (show card S ≤ 2 by omega)
    change _ ≤ 1 at h1
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := twoVerts hc
  have h1 : palette c S ≤ [col c x y].length := by
    apply lenSubset (distinctErase _)
    intro i hi
    obtain ⟨e,⟨ha,hb⟩,rfl⟩ := (memColors _).mp hi
    have hab : e.val.1 ≠ e.val.2 := by have := e.property;omega
    have hc : c e = col c e.val.1 e.val.2 := by simp [col,edgeBetween,e.property]
    rw [List.mem_singleton,hc]
    by_cases h : e.val.1=x
    · exact (colSym c _ _).trans (he _ _ _ hb ha hy hab.symm (by grind) |>.trans (by rw [h]))
    rw [colSym c e.val.1]
    exact (he _ _ _ hb ha hx hab.symm h).trans (he _ _ _ ha hx hy h hxy)
  simp at h1
  omega

theorem lowTriple (hr : rainbow c R)
    (hS : 2 ≤ palette c S) (hJ : card (outside S)=J.sum)
    (hp : hasPath (externalFresh c R S) (outside S) (card (outside S))) :
    HasRainbowCopy c (3::J) := by
  obtain ⟨x,y,z,hx,hy,hz,hn,hc⟩ := twoColorTriple hS
  obtain ⟨P,hp,hl⟩ := hp
  obtain ⟨ps,hq,hi,hg⟩ := Packs.cut hp (hl.trans hJ)
  have hh : ∀ e ∈ ps.flatMap pathEdges, R e ∧ c e ∉ colors c (endsIn S) := by
    intro e he
    obtain ⟨Q,hm,ha⟩ := List.mem_flatMap.mp he
    exact hg _ hm _ ha
  have he : ((ps.flatMap pathEdges).map c).Nodup :=
    mappedDistinct (copyDistinct hq.2) (fun e h f h' => repInject hr (hh e h).1 (hh f h').1)
  apply tripleOff hq he (fun h => hi _ h hx) (fun h => hi _ h hy) (fun h => hi _ h hz) hn hc
  · intro hu
    obtain ⟨e,he,he'⟩ := List.mem_map.mp hu
    exact (hh e he).2 (he'.symm ▸ lowColor c hx hy (by simp at hn;grind))
  intro hu
  obtain ⟨e,he,he'⟩ := List.mem_map.mp hu
  exact (hh e he).2 (he'.symm ▸ lowColor c hy hz (by simp at hn;grind))


theorem Trial.highSize (h : Trial c J N D) (hr : rep c G)
    (h0 : 5 ≤ N) (hk : chooseTwo (N-2)+2 ≤ UsesColors c)
    (hn : chooseTwo (N-2)+n+7 ≤ UsesColors c+2*N)
    (hl : Level c G d) : N-2 ≤ card (upperRows G d) := by
  let S := lowerRows G d
  have hp := hl.spokes.price hr.1
  rw [repSize hr] at hp
  have ha := h.host
  have h1 := nextChoose (N-4)
  have h2 := nextChoose (N-3)
  rw [show N-4+1=N-3 by omega] at h1
  rw [show N-3+1=N-2 by omega] at h2
  have h3 := hl.no.bound
  have h4 := cardOutside S
  have h5 := countCap (externalFresh c G S) (outside S)
  change N-2 ≤ card (outside S)
  change UsesColors c ≤ countIn (externalFresh c G S) (outside S)+palette c S+card (outside S) at hp
  change palette c S ≤ card S-1 at h3
  apply Nat.le_of_not_gt
  intro hsmall
  have he : N-3 ≤ card (outside S) := by
    apply Nat.le_of_not_gt
    intro h'
    have := chooseMonotone (show card (outside S) ≤ N-4 by omega)
    omega
  have heq : card (outside S)=N-3 := by omega
  rw [heq] at h5
  have hp2 : 2 ≤ palette c S := by omega
  apply h.avoid
  apply lowTriple hr.1 hp2 (by have := h.order;omega)
  apply denseTrace (by omega)
  rw [heq]
  omega

theorem Trial.notLarge (h : Trial c J N D)
    (hn : n ≤ UsesColors c) (hN : 1 ≤ N) : D+1 < 3*N := by
  obtain ⟨G,hr⟩ := getRep c
  apply Nat.lt_of_not_ge
  intro hd
  have ht : noTriangle c (allV n) := by
    intro x y z _ _ _ hv
    have := h.degree hr x
    have := h.degree hr y
    have := h.degree hr z
    have := h.triangle hr hv
    omega
  have hcap := ht.bound
  rw [paletteAll,cardAll] at hcap
  have := h.host
  omega

end
end MixedForest
