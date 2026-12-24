import MixedForest.Cut

/-!
# Pruning while preserving the smaller palette
At each deletion the maximum degree pays a threshold. The removed vertices
retain their original degrees, which dominate every remaining degree.
-/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {a b g c₀ r d : Nat}

theorem chooseMonotone (h : a ≤ b) : chooseTwo a ≤ chooseTwo b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem splitExact (h : b ≤ n) : splitValue n b + chooseTwo (b+1) = b*n := by
  unfold splitValue
  apply Nat.sub_add_cancel
  by_cases hz : b = 0
  · simp [hz,chooseTwo]
  have h1 := Nat.mul_le_mul_left b (show b+1 ≤ 2*n by omega)
  rw [Nat.mul_left_comm, Nat.mul_comm b (b+1)] at h1
  unfold chooseTwo
  rw [Nat.add_sub_cancel]
  omega

theorem splitComplement (h : a + b = n) :
    chooseTwo a + splitValue n b = chooseTwo n := by
  have h1 := twiceChoose a
  have h2 := twiceChoose (b+1)
  have h3 := twiceChoose n
  have := splitExact (b:=b) (n:=n) (by omega)
  grind

theorem splitSum (h : a + b ≤ n) :
    splitValue n (a+b) = splitValue n a + splitValue (n-a) b := by
  have h1 := splitComplement (a:=n-a) (b:=a) (n:=n) (by omega)
  have h2 := splitComplement (a:=n-(a+b)) (b:=b) (n:=n-a) (by omega)
  have h3 := splitComplement (a:=n-(a+b)) (b:=a+b) (n:=n) (by omega)
  omega

theorem splitMono (hab : a ≤ b) (hbn : b ≤ n) : splitValue n a ≤ splitValue n b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [splitSum hbn]
  omega

theorem splitStep (h : g < m) :
    splitValue (m-1) g + g = splitValue m g := by
  have h1 := splitExact (n:=m-1) (b:=g) (by omega)
  have h2 := splitExact (Nat.le_of_lt h)
  have h3 : m-1+1=m := by omega
  have ht := congrArg (g*·) h3
  rw [Nat.mul_add,Nat.mul_one] at ht
  omega

theorem meetPrice (G : Graph n) (S : VSet n) :
    size G ≤ countIn G S + splitValue n (card (outside S)) := by
  let L : Graph n := fun e => ¬endsIn S e
  have h1 : size (complete n) = size (endsIn S) + size L :=
    splitSize _ _ _ (by intro e; unfold complete L; grind) (fun _ h ht => ht h)
  rw [completeCount,cliqueCount] at h1
  have h2 := splitComplement (cardOutside S)
  have h3 : size G = countIn G S + size (fun e => G e ∧ L e) :=
    splitSize _ _ _ (by intro e;unfold induced L; grind) (fun _ h ht => ht.2 h.2)
  have h4 : size (fun e => G e ∧ L e) ≤ size L := monoSize (fun _ h => h.2)
  omega

theorem afterFew (G : Graph n) (S : VSet n) (h : a+g ≤ n)
    (hk : splitValue n (a+g) + c₀ ≤ size G) (hs : card (outside S) ≤ a) :
    splitValue (card S) g + c₀ ≤ countIn G S := by
  have ht := cardOutside S
  have h1 := splitMono (a:=card (outside S)+g) (b:=a+g) (by omega) h
  rw [splitSum (by omega),show n - card (outside S) = card S by omega] at h1
  have := meetPrice G S
  omega

structure Pruned (G : Graph n) (g c₀ r : Nat) (S : VSet n) : Prop where
  good : splitValue (card S) g + c₀ ≤ countIn G S
  paid : countIn G S + card (outside S) * (g+r) ≤ size G
  ordered : ∀ x y, outside S x → S y → degreeIn G S y ≤ deg G x

theorem Pruned.bound (hp : Pruned G g c₀ r S)
    (hs : size G = splitValue n (a+g) + c₀) (hn : 1 ≤ n)
    (hb : a + g ≤ n) (hr : n ≤ 20*r) :
    card (outside S) ≤ 20*a := by
  have hx := cardOutside S
  have hL : g*card S ≤ splitValue (card S) g + chooseTwo (g+1) := by
    unfold splitValue;omega
  have h1 := splitExact hb
  have h2 := chooseMonotone (a:=g+1) (b:=a+g+1) (by omega)
  have h3 := hp.good
  have h4 := hp.paid
  have h5 := congrArg (g*·) hx
  rw [Nat.mul_add,Nat.mul_comm g (card (outside S))] at h5
  rw [Nat.add_mul] at h1
  rw [Nat.mul_add] at h4
  have ht : card (outside S) * r ≤ a*n := by omega
  apply Nat.le_of_mul_le_mul_right _ hn
  have hu := Nat.mul_le_mul_left (card (outside S)) hr
  rw [Nat.mul_left_comm] at hu
  rw [Nat.mul_assoc]
  omega

theorem prune (G : Graph n) (h0 : splitValue n g + c₀ ≤ size G) (r : Nat) :
    ∃ S, Pruned G g c₀ r S ∧
    ((∀ x, S x → degreeIn G S x < g+r) ∨
      ∃ x, S x ∧ countIn G (without S x) < splitValue (card (without S x)) g + c₀) := by
  let P (s : Nat) := ∃ S, Pruned G g c₀ r S ∧ card (outside S) = s
  have hstart : P (card (outside (allV n))) := by
    have h := cardOutside (allV n)
    rw [cardAll] at h
    refine ⟨allV n,⟨by rwa [cardAll,countAllEdges],?_,fun x _ hh => (hh trivial).elim⟩,rfl⟩
    rw [show card (outside (allV n)) = 0 by omega,Nat.zero_mul,countAllEdges]
    omega
  obtain ⟨_,⟨S,hp,rfl⟩,hmax⟩ := attain P n ⟨_,hstart⟩
    (by rintro _ ⟨A,_,rfl⟩;have := cardOutside A;omega)
  refine ⟨S,hp,?_⟩
  by_cases h : ∀ x, S x → degreeIn G S x < g+r
  · exact .inl h
  obtain ⟨w,hw,hlo⟩ : ∃ w, S w ∧ g+r ≤ degreeIn G S w := by
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => Nat.lt_of_not_ge (fun hd => hn ⟨x,hx,hd⟩))
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := attain
    (fun d => ∃ x, S x ∧ degreeIn G S x = d) (card S) ⟨_,w,hw,rfl⟩
    (by rintro _ ⟨z,_,rfl⟩; exact degreeCap _ _ _)
  have hpay := Nat.le_trans hlo (hm _ ⟨w,hw,rfl⟩)
  let T := without S x
  by_cases he : splitValue (card T) g + c₀ ≤ countIn G T
  · have h1 : card (outside T) = card (outside S)+1 := by
      have := removeOneCard hx
      have h2 := cardOutside T
      have h3 := cardOutside S
      unfold T at *
      omega
    have hnew : Pruned G g c₀ r T := by
      refine ⟨he,?_,?_⟩
      · rw [h1,Nat.succ_mul]
        have h2 := hp.paid
        rw [eraseCount G S x] at h2
        unfold T;omega
      intro y z hy hz
      have hd := degreeMono (G:=G) (H:=G) (S:=T) (T:=S)
        (fun _ h => h.1) (fun _ h _ => h) z
      by_cases hxy : y = x
      · subst y
        have hlt : degreeIn G S x ≤ deg G x :=
          cardMono (S:=neighbors (induced G S) x) (fun _ h => (indAdj.mp h).1)
        exact Nat.le_trans hd (Nat.le_trans (hm _ ⟨z,hz.1,rfl⟩) hlt)
      exact Nat.le_trans hd (hp.ordered y z (fun h => hy ⟨h,hxy⟩) hz.1)
    have := hmax _ ⟨T,hnew,rfl⟩
    omega
  exact .inr ⟨x,hx,Nat.lt_of_not_ge he⟩


/-- A stop caused by the color threshold has already removed at least a
vertices. The unused part of the color budget is smaller than the next degree. -/
theorem pruneBlocked (hx : S x) (hs : size G = splitValue n (a+g) + c₀)
    (hb : a+g ≤ n)
    (hstop : countIn G (without S x) < splitValue (card (without S x)) g + c₀) :
    a ≤ card (outside S) ∧
      a*n < size (fun e => G e ∧ meets (outside S) e) +
        degreeIn G S x + chooseTwo (a+g+1) := by
  have h1 := removeOneCard hx
  have ht := cardOutside S
  have h2 := cardOutside (without S x)
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    exact Nat.not_le_of_gt hstop
      (afterFew G (without S x) hb (Nat.le_of_eq hs.symm) (by omega))
  have hit : size G = countIn G S + size (fun e => G e ∧ meets (outside S) e) := by
    apply splitSize
    · intro e; unfold induced endsIn meets outside;grind
    intro e h h';unfold induced endsIn at h; unfold meets outside at h';grind
  have h3 := splitExact hb
  have h4 := eraseCount G S x
  have h5 : splitValue (card (without S x)) g ≤ g*n := by
    unfold splitValue
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_mul] at h3
  omega

def stepDegree (n : Nat) := (n+19)/20

theorem prunedSet (G : Graph n) (h0 : size G = splitValue n (a+g) + c₀)
    (hn : 1 ≤ n) (hb : a+g ≤ n) :
    ∃ S, Pruned G g c₀ (stepDegree n) S ∧ card (outside S) ≤ 20*a ∧
    ((∀ x, S x → degreeIn G S x < g+stepDegree n) ∨
      ∃ x, S x ∧ countIn G (without S x) < splitValue (card (without S x)) g + c₀) := by
  have h : splitValue n g + c₀ ≤ size G := by
    rw [h0]
    exact Nat.add_le_add_right (splitMono (by omega) hb) _
  obtain ⟨S,hp,he⟩ := prune G h (stepDegree n)
  exact ⟨S,hp,hp.bound h0 hn hb (by unfold stepDegree;omega),he⟩

end
end MixedForest
