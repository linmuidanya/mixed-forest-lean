import MixedForest.HighSize

/-! # Balancing representative degrees by one-color exchanges -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {e f : Edge n} {D : Nat}

theorem natMinimum (P : Nat → Prop) (he : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := he
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hh : ∃ j, j<i ∧ P j
    · obtain ⟨j,hj,hj'⟩ := hh; exact ih j hj hj'
    exact ⟨i,hi,fun j h => Nat.le_of_not_gt (fun h' => hh ⟨j,h',h⟩)⟩

def energy (G : Graph n) :=
  ((List.finRange n).map fun v => deg G v * deg G v).sum

structure Balanced (c : Coloring n) (G : Graph n) : Prop where
  full : rep c G
  best : ∀ R, rep c R → energy G ≤ energy R

structure Selected (c : Coloring n) (G : Graph n) (D : Nat) : Prop extends Balanced c G where
  top : ∀ R, Balanced c R → countIn R (upperRows R D) ≤ countIn G (upperRows G D)

theorem selectBalanced (c : Coloring n) (D : Nat) : ∃ G, Selected c G D := by
  obtain ⟨R,hr⟩ := getRep c
  obtain ⟨_,⟨G,hg,rfl⟩,hl⟩ :=
    natMinimum (fun i => ∃ G, rep c G ∧ energy G=i) ⟨_,_,hr,rfl⟩
  have hb : Balanced c G := ⟨hg,fun H h => hl _ ⟨H,h,rfl⟩⟩
  obtain ⟨_,⟨H,hh,rfl⟩,ht⟩ := attain (fun i => ∃ R, Balanced c R ∧ countIn R (upperRows R D)=i)
    (UsesColors c) ⟨_,G,hb,rfl⟩ (by
      rintro _ ⟨R,hR,rfl⟩
      rw [←repSize hR.full]
      exact monoSize (fun _ h => h.1))
  exact ⟨H,hh,fun R h => ht _ ⟨R,h,rfl⟩⟩

theorem sizeAtEdge (H : Graph n) (e : Edge n) :
    size (n:=n) (fun f => f=e ∧ H f) = if H e then 1 else 0 := by
  split
  · next he =>
    apply lenAgree (r:=[e]) (edgeListNodup _) (by simp)
    intro f
    rw [memEdges,List.mem_singleton]
    exact ⟨And.left,by rintro rfl;exact ⟨rfl,he⟩⟩
  next he =>
    have hh : edges (n:=n) (fun f => f=e ∧ H f) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro f hf
      have h := (memEdges _).mp hf
      exact he (h.1 ▸ h.2)
    exact congrArg List.length hh

theorem exactSwitch (hr : rainbow c G) (hf : G f) (he : c e=c f) (H : Graph n) :
    size (fun g => swapIn c G e g ∧ H g) + (if H f then 1 else 0) =
    size (fun g => G g ∧ H g) + (if H e then 1 else 0) := by
  let K : Graph n := fun g => G g ∧ c g ≠ c e ∧ H g
  have h1 : size (fun g => swapIn c G e g ∧ H g) =
      size K + size (n:=n) (fun g => g=e ∧ H g) :=
    splitSize _ _ _ (by unfold swapIn K;grind) (by unfold K;grind)
  have h2 : size (fun g => G g ∧ H g) =
      size K + size (n:=n) (fun g => g=f ∧ H g) :=
    splitSize _ _ _ (by
      intro g
      have hi : G g → c g = c f → g=f := fun h => repInject hr h hf
      unfold K;grind) (by unfold K;grind)
  rw [h1,h2,sizeAtEdge,sizeAtEdge]
  omega

theorem switchDegrees (hr : rainbow c G) (hf : G f) (he : c e=c f)
    (h1 : f ∈ edgeBetween a x) (h2 : e ∈ edgeBetween x y) (hd : [a,x,y].Nodup)
    (v : Fin n) :
    deg (swapIn c G e) v + (if v=a then 1 else 0) =
      deg G v + (if v=y then 1 else 0) := by
  have hx := exactSwitch hr hf he (fun g => incident g v)
  rw [incidentSize,incidentSize] at hx
  unfold incident at hx
  simp at hd
  rcases pairVertices h1 with h|h <;> rcases pairVertices h2 with h'|h' <;> grind


theorem energyCompare (ha : a ≠ y)
    (h : ∀ v, deg R v + (if v=a then 1 else 0) = deg G v + (if v=y then 1 else 0)) :
    energy R + 2*deg G a = energy G + 2*deg G y + 2 := by
  have hp := List.perm_cons_erase (List.mem_finRange a)
  have hy := (List.mem_cons.mp (hp.mem_iff.mp (List.mem_finRange y))).resolve_left ha.symm
  have ht := hp.trans ((List.perm_cons_erase hy).cons a)
  let W := ((List.finRange n).erase a).erase y
  have hh : (a::y::W).Nodup := ht.nodup_iff.mp (List.nodup_finRange n)
  rw [List.nodup_cons,List.nodup_cons] at hh
  have h1 : ∀ v ∈ W, deg R v = deg G v := by
    intro v hv
    have hv1 : v ≠ a := fun h => hh.1 (List.mem_cons_of_mem _ (h ▸ hv))
    have hv2 : v ≠ y := fun h => hh.2.1 (h ▸ hv)
    simpa [hv1,hv2] using h v
  have h2 : W.map (fun v => deg R v * deg R v) = W.map (fun v => deg G v * deg G v) :=
    List.map_congr_left fun v hv => by rw [h1 v hv]
  have he (G : Graph n) : energy G = deg G a * deg G a + (deg G y * deg G y +
      (W.map (fun v => deg G v * deg G v)).sum) := by
    exact perm_total (ht.map (fun v => deg G v * deg G v))
  rw [he,he,h2]
  have ha' := h a
  have hy' := h y
  simp [ha,ha.symm] at ha' hy'
  rw [←ha',hy']
  grind

structure Move (c : Coloring n) (G R : Graph n) (a x y : Fin n) : Prop where
  full : rep c R
  xy : adj G a x
  ay : adj G a y
  ne : x ≠ y
  degree : ∀ v, deg R v + (if v=a then 1 else 0) =
    deg G v + (if v=y then 1 else 0)
  exactCut : ∀ S, ¬ S x → countIn R S = countIn G S

theorem makeMove (hr : rep c G) (ha : adj G a x) (hb : adj G a y)
    (hne : x ≠ y) (hc : col c x y = col c a x) : ∃ R, Move c G R a x y := by
  obtain ⟨e,he⟩ := getEdge hne
  obtain ⟨f,hf,hg⟩ := ha
  have heq : c e=c f := (eqCol _ he).trans (hc.trans (eqCol _ hf).symm)
  have ha' : adj G a x := ⟨f,hf,hg⟩
  refine ⟨_,exchange hr e,ha',hb,hne,
    switchDegrees hr.1 hg heq hf he (by simp [adjNe ha',adjNe hb,hne]),?_⟩
  intro S hx
  have h1 : ¬ endsIn S e := by
    intro h
    have := (pairEnds he).1
    unfold incident at this
    unfold endsIn at h
    grind
  have h2 : ¬ endsIn S f := by
    intro h
    have := (pairEnds hf).2.1
    unfold incident at this
    unfold endsIn at h
    grind
  have ht := exactSwitch hr.1 hg heq (endsIn S)
  rw [ite_eq_right h1,ite_eq_right h2] at ht
  exact ht

theorem Move.shift (h : Move c G R a x y) :
    deg R a+1 = deg G a ∧ deg R y = deg G y+1 ∧
    ∀ v, v ≠ a → v ≠ y → deg R v = deg G v := by
  have hn := adjNe h.ay
  exact ⟨by simpa [hn] using h.degree a,by simpa [hn.symm] using h.degree y,
    fun v hv hv' => by simpa [hv,hv'] using h.degree v⟩

theorem Move.bound (h : Move c G R a x y) (hg : Balanced c G) :
    deg G a ≤ deg G y + 1 ∧ (deg G y+1=deg G a → Balanced c R) := by
  have ha := energyCompare (adjNe h.ay) h.degree
  have hb := hg.best _ h.full
  refine ⟨by omega,fun he => ⟨h.full,?_⟩⟩
  intro H hh
  have := hg.best _ hh
  omega


theorem moveSome (hg : rep c G) (hs : spokeRule c G S)
    (ha : adj G a x) (hb : adj G a y) (hx : S x) (hy : S y)
    (hne : x ≠ y) : (∃ R, Move c G R a x y) ∨ (∃ R, Move c G R a y x) := by
  rcases hs _ _ _ hx hy hne ha hb with h|h
  · exact .inl (makeMove hg ha hb hne h)
  exact .inr (makeMove hg hb ha hne.symm ((colSym _ _ _).trans h))

theorem Balanced.atMostOne (hg : Balanced c G) (hs : spokeRule c G S)
    (hi : inside T S) (hh : ∀ t, T t → deg G t+2 ≤ deg G a) :
    card (into G T a) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,y,⟨hx,ha⟩,⟨hy,hb⟩,hne⟩ := twoVerts h
  have := hh _ hx
  have := hh _ hy
  rcases moveSome hg.full hs ha hb (hi x hx) (hi y hy) hne with ⟨R,hr⟩|⟨R,hr⟩
  all_goals have := (hr.bound hg).1;omega

theorem upperDegreeSplit (G : Graph n) (ha : ¬S a) :
    deg G a = degreeIn G (outside S) a + card (into G S a) := by
  have hh := degreeDiff G (S:=allV n) (A:=S) (fun _ _ => trivial) (x:=a) trivial ha
  rw [degreeIn,inducedUniverse,show diffV (allV n) S=outside S by
    funext v;apply propext;simp [diffV,outside,allV]] at hh
  exact hh

theorem Balanced.levelLoss (hg : Balanced c G) (hs : spokeRule c G (lowerRows G D))
    (hh : upperRows G D a) :
    card (into G (lowerRows G D) a) ≤ atLevel G D+1 := by
  let S := lowerRows G D
  let T := levelSet G D
  have h := hg.atMostOne (a:=a) hs (diff_in S T) (by
    unfold S T lowerRows levelSet at *
    unfold upperRows outside lowerRows at hh
    intro t ht
    unfold diffV at ht
    omega)
  have he : into G (diffV S T) a = diffV (into G S a) T := by
    funext v; apply propext
    unfold into diffV;grind
  rw [he] at h
  have := cardAfter (into G S a) T
  change card (into G S a) ≤ card T+1
  omega

theorem Balanced.levelInternal (hg : Balanced c G) (hs : Level c G D)
    (hh : upperRows G D a) :
    D ≤ degreeIn G (upperRows G D) a + atLevel G D := by
  have h := hg.levelLoss hs.spokes hh
  have h' := upperDegreeSplit G (S:=lowerRows G D) (a:=a) hh
  unfold upperRows outside lowerRows at *
  omega

end
end MixedForest
