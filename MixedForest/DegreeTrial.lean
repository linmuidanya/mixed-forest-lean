import EvenForest.CycleUpper
import MixedForest.Coalesce

/-! # A triangle-deletion test on a complete host -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {d N H₀ D : Nat}

structure Trial (c : Coloring n) (J : List Nat) (N D : Nat) : Prop where
  order : N = J.sum+3
  host : N ≤ n
  avoid : ¬HasRainbowCopy c (3::J)
  center : antiRamsey (n-1) J + n ≤ UsesColors c
  triple : antiRamsey (n-3) J + D + 1 ≤ UsesColors c

theorem Trial.degree (h : Trial c J N D) (hr : rep c G) (x : Fin n) : deg G x < N := by
  apply Nat.lt_of_not_ge
  intro hx
  apply h.avoid
  apply addCenter hr.1 (x:=x) (by rw [←h.order];exact hx)
  have he := eraseCount G (allV n) x
  have hh := usualBound (G:=G) (S:=allV n) (x:=x) trivial
  rw [countAllEdges,repSize hr] at he
  rw [cardAll] at hh
  have := h.center
  omega

theorem Trial.triangle (h : Trial c J N D) (hr : rep c G)
    (hv : vivid c x y z) :
    D + (if adj G x y then 1 else 0) + (if adj G y z then 1 else 0) +
      (if adj G x z then 1 else 0) < deg G x + deg G y + deg G z + 2 := by
  have ha := h.triple
  have ht := triangleBudget hr.1 hv h.avoid
  have he := threeDeletion (vividNodup hv) G
  rw [repSize hr] at he
  omega

theorem Trial.spokes (h : Trial c J N D) (hr : rep c G)
    (hv : vivid c x y z) (he : adj G x y) (hf : adj G y z) :
    D+2 < deg G x + deg G y + deg G z := by
  have ha := h.triple
  have ht := triangleSpokes hr.1 hv h.avoid he hf
  have hh := threeDeletion (vividNodup hv) G
  rw [repSize hr,ite_eq_left he,ite_eq_left hf] at hh
  omega

def lowerRows (G : Graph n) (d : Nat) : VSet n := fun v => deg G v ≤ d
def upperRows (G : Graph n) (d : Nat) : VSet n := outside (lowerRows G d)
def levelSet (G : Graph n) (d : Nat) : VSet n := fun v => deg G v = d
def atLevel (G : Graph n) (d : Nat) : Nat := card (levelSet G d)
def noTriangle (c : Coloring n) (S : VSet n) : Prop :=
  ∀ x y z, S x → S y → S z → ¬ vivid c x y z
def spokeRule (c : Coloring n) (G : Graph n) (S : VSet n) : Prop :=
  ∀ a x y, S x → S y → x ≠ y → adj G a x → adj G a y →
    col c x y = col c a x ∨ col c x y = col c a y

structure Level (c : Coloring n) (G : Graph n) (d : Nat) : Prop where
  no : noTriangle c (lowerRows G d)
  spokes : spokeRule c G (lowerRows G d)

theorem forkOrTriangle (hr : rainbow c G) (ha : adj G a x) (hb : adj G a y) (he : x ≠ y) :
    vivid c x a y ∨ col c x y = col c a x ∨ col c x y = col c a y := by
  have h1 : col c a x ≠ col c a y := fun h => he (spokeUnique hr ha hb h)
  simp [vivid,colSym c x a]
  grind

theorem Trial.spokeRuleAt (h : Trial c J N D) (hr : rep c G)
    (hd : N+2*d ≤ D+3) : spokeRule c G (lowerRows G d) := by
  intro a x y hx hy hneq ha hb
  rcases forkOrTriangle hr.1 ha hb hneq with hv|h'
  · have h₁ := h.spokes hr hv (adjSym ha) hb
    have h₂ := h.degree hr a
    unfold lowerRows at *
    omega
  exact h'

theorem Trial.admissible (h : Trial c J N D) (hr : rep c G)
    (h1 : 3*d+2 ≤ D) (h2 : N+2*d ≤ D+3) : Level c G d := by
  refine ⟨?_,h.spokeRuleAt hr h2⟩
  intro x y z hx hy hz hv
  have := h.triangle hr hv
  unfold lowerRows at *
  omega

theorem vividAdj (hr : rainbow c G) (he : adj G x y) (hf : adj G y z)
    (hg : adj G z x) : vivid c x y z := by
  have h1 : col c y x ≠ col c y z :=
    fun h => adjNe hg (spokeUnique hr (adjSym he) hf h).symm
  have h2 : col c x y ≠ col c x z :=
    fun h => adjNe hf (spokeUnique hr he (adjSym hg) h)
  have h3 : col c z y ≠ col c z x :=
    fun h => adjNe he (spokeUnique hr (adjSym hf) hg h).symm
  rw [colSym c y x] at h1
  rw [colSym c z y,colSym c z x] at h3
  simp [vivid,h1,h2,h3]

theorem triangleSafe (h : noTriangle c S) : safe c S 3 := by
  intro P hp hl hr
  rcases P with _|⟨x,_|⟨y,_|⟨z,Q⟩⟩⟩ <;> simp at hl
  subst Q
  have hi (a b : Fin n) (hne : a ≠ b)
      (ha : ∀ e ∈ edgeBetween a b, cycleGraph [x,y,z] e) :
      adj (cycleGraph [x,y,z]) a b := by
    obtain ⟨e,he⟩ := getEdge hne
    exact ⟨e,he,ha _ he⟩
  have hd := hp.2.1
  simp at hd
  apply h x y z (hp.2.2.1 _ (by simp [verts])) (hp.2.2.1 _ (by simp [verts]))
    (hp.2.2.1 _ (by simp [verts]))
  apply vividAdj hr
  all_goals
    apply hi _ _ (by grind)
    intro e he
    simp [cycleGraph,pathGraph,onEdges,pathEdges,he]

theorem noTriangle.bound (h : noTriangle c S) : palette c S ≤ card S-1 := by
  have hh := upper (by decide) (triangleSafe h)
  simpa only [show 3-1=2 by decide,valTwo] using hh


def externalFresh (c : Coloring n) (G : Graph n) (S : VSet n) : Graph n :=
  EvenForest.discard c G (colors c (endsIn S))

theorem lowColor (c : Coloring n) (hx : S x) (hy : S y) (hne : x ≠ y) :
    col c x y ∈ colors c (endsIn S) := by
  obtain ⟨e,he⟩ := getEdge hne
  exact (memColors _).mpr ⟨e,edgeEnds he hx hy,eqCol c he⟩

theorem externalSpoke (ha : adj (externalFresh c G S) a x) :
    adj G a x ∧ col c a x ∉ colors c (endsIn S) := by
  obtain ⟨e,he,hf,hb⟩ := ha
  exact ⟨⟨e,he,hf⟩,by rwa [←eqCol c he]⟩

theorem spokeRule.freshBound (hs : spokeRule c G S) (x : Fin n) :
    card (into (externalFresh c G S) S x) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨a,b,⟨ha,h1⟩,⟨hb,h2⟩,hne⟩ := twoVerts h
  obtain ⟨h3,h4⟩ := externalSpoke h1
  obtain ⟨h5,h6⟩ := externalSpoke h2
  have h7 := lowColor c ha hb hne
  rcases hs _ _ _ ha hb hne h3 h5 with h|h
  · exact h4 (h ▸ h7)
  exact h6 (h ▸ h7)

theorem outsideOutside (S : VSet n) : outside (outside S) = S := by
  funext x
  exact propext not_not

theorem outsidePrice (hd : ∀ a, ¬ S a → card (into G S a) ≤ d) :
    size G ≤ countIn G (outside S) + countIn G S + card (outside S)*d := by
  let K : Graph n := fun e => G e ∧ ¬ endsIn (outside S) e
  have hm := removeCost (G:=K) (A:=outside S) (d:=d) (by
    intro x hx
    apply Nat.le_trans _ (hd x hx)
    apply cardMono
    intro y hy
    obtain ⟨e,he,hg,hne⟩ := hy
    refine ⟨?_,e,he,hg⟩
    unfold outside at hx
    unfold endsIn outside at hne
    rcases pairVertices he with h|h <;> grind)
  rw [outsideOutside] at hm
  have he : size G = countIn G (outside S) + size K :=
    splitSize G _ K (by unfold induced K;grind) (by unfold induced K;grind)
  have hc := monoCount (S:=S) (show subgraph K G from fun _ h => h.1)
  omega

theorem spokeRule.price (hr : rainbow c G) (hs : spokeRule c G S) :
    size G ≤ countIn (externalFresh c G S) (outside S) + palette c S + card (outside S) := by
  have hd := discardLoss hr (allV n) (colors c (endsIn S))
  rw [countAllEdges,countAllEdges] at hd
  have h0 : countIn (externalFresh c G S) S = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨x,y,hx,hy,hxy⟩ := someEdge h
    exact (externalSpoke hxy).2 (lowColor _ hx hy (adjNe hxy))
  have h1 := outsidePrice (S:=S) (fun x _ => hs.freshBound x)
  rw [h0,Nat.mul_one] at h1
  unfold externalFresh at *
  unfold palette
  omega

theorem spokeRule.edgeBound (hr : rainbow c G)
    (hs : spokeRule c G S) (ht : noTriangle c S) (_hn : 0 < n) :
    size G ≤ countIn G (outside S) + (n-1) := by
  by_cases hz : card S=0
  · have heq : outside S=allV n := by
      funext x
      exact propext ⟨fun _ => trivial,fun _ h => by have := removeOneCard h;omega⟩
    rw [heq,countAllEdges]
    omega
  have hp := hs.price hr
  have := ht.bound
  have := cardOutside S
  have := monoCount (show subgraph (externalFresh c G S) G from fun _ h => h.1) (outside S)
  omega

end
end MixedForest
