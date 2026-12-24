import MixedForest.FourCore

/-! # The joint price of two disjoint edges across a five-vertex residual -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem reserveEdgePrice (hr : Reserved c R u v (allV n)) (ha : adj R x y) :
    UsesColors c + 1 ≤ countIn R (free u v) +
      degreeIn R (allV n) x + degreeIn R (allV n) y := by
  have h1 := hr.best _ _ _ hr.full ha trivial trivial
  have ht := eraseCount R (allV n) y
  have hq := eraseCount R (without (allV n) y) x
  have hd := eraseDegree R (S:=allV n) (x:=y) (y:=x) trivial trivial (adjNe ha)
  rw [free_eq] at hq
  rw [countAllEdges,repSize hr.full] at ht
  rw [ite_eq_left (adjSym ha)] at hd
  omega

theorem pairBudget (G : Graph n) (hx : A x) (hy : A y) (hxy : x ≠ y) :
    countIn G A + countIn G (diffV (allV n) (without (without A x) y)) =
    countIn G (without (without A x) y) + countIn G (diffV (allV n) A) +
      degreeIn G (allV n) x + degreeIn G (allV n) y := by
  have ht := lowStep G (S:=allV n) (fun _ _ => trivial) hx
  have hu := lowStep G (S:=allV n) (A:=without A x) (x:=y)
    (fun _ _ => trivial) ⟨hy,hxy.symm⟩
  omega

theorem edgePos (ha : adj G x y) (hx : S x) (hy : S y) : 1 ≤ countIn G S := by
  obtain ⟨e,_,h⟩ := indAdj.mpr ⟨ha,hx,hy⟩
  exact List.length_pos_of_mem ((memEdges _).mpr h)

theorem fivePrice (hr : Reserved c R u v (allV n))
    (hm : card (free u v)=5) (hK : 9 ≤ UsesColors c)
    (hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z)
    (hx : free u v x) (hy : free u v y) (ha : free u v a) (hb : free u v b)
    (hxy : adj R x y) (hab : adj R a b) (hna : free x y a) (hnb : free x y b) :
    5 ≤ countIn R (free u v) := by
  let B := without (without (free u v) x) y
  let T := without (without B a) b
  have ha' : B a := ⟨⟨ha,hna.1⟩,hna.2⟩
  have hb' : B b := ⟨⟨hb,hnb.1⟩,hnb.2⟩
  have h1 := pairBudget R hx hy (adjNe hxy)
  have h2 := pairBudget R ha' hb' (adjNe hab)
  have h3 := reserveEdgePrice hr hxy
  have h4 := reserveEdgePrice hr hab
  have h5 : card T=1 := by
    have := removeOneCard hx
    have := removeOneCard (X:=without (free u v) x) (x:=y) ⟨hy,(adjNe hxy).symm⟩
    have := removeOneCard ha'
    have := removeOneCard (X:=without B a) (x:=b) ⟨hb',(adjNe hab).symm⟩
    unfold T B at *; omega
  have h6 := minCharge (G:=R) (S:=allV n) (A:=T) (k:=1) (fun _ _ => trivial)
    (fun z hz => Nat.le_trans (hd z hz.1.1.1.1)
      (degreeMono (fun _ _ => trivial) (fun _ h _ => h) _))
  have h7 : 1 ≤ countIn R (diffV (allV n) (free u v)) :=
    edgePos hr.pair ⟨trivial,fun h => h.1 rfl⟩ ⟨trivial,fun h => h.2 rfl⟩
  rw [countAllEdges,repSize hr.full,h5] at h6
  unfold T B at *
  omega


theorem noIsolatedPath (h : 2 ≤ card S) (h' : card S ≤ 3)
    (hd : ∀ x, S x → 1 ≤ degreeIn G S x) : hasPath G S (card S) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,x,hx,hi,hj,hk,_⟩ := pathIndex h hn
  have := hd _ hx
  omega

theorem disconnectedFive (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (ht : F.sum = 7) (hk : 8 + spanExtra F ≤ UsesColors c)
    (hm : card (free u v)=5)
    (hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z)
    (hno : ¬HasRainbowCopy c F)
    (ha : inside A (free u v)) (hb : inside B (free u v)) (hab : apart A B)
    (ha' : card A = 2) (hb' : card B = 3)
    (hca : sealedSet R (free u v) A) (hcb : sealedSet R (free u v) B)
    (he : countIn R (free u v) = countIn R A + countIn R B) : False := by
  have hda : ∀ x, A x → 1 ≤ degreeIn R A x := fun x hx =>
    by rw [←restrictDegree ha hca hx]; exact hd x (ha _ hx)
  have hdb : ∀ x, B x → 1 ≤ degreeIn R B x := fun x hx =>
    by rw [←restrictDegree hb hcb hx]; exact hd x (hb _ hx)
  obtain ⟨P,hp,hl⟩ := noIsolatedPath (by omega) (by omega) hda
  obtain ⟨Q,hq,hj⟩ := noIsolatedPath (by omega) (by omega) hdb
  by_cases h3 : 3 ∈ F
  · exact hno (threePack hr.full hr.pair (pathWiden hq hb) (pathWiden hp ha)
      (fun i h h' => hab _ (hp.2.2.1 _ h') (hq.2.2.1 _ h)) h2 h3 (by decide) (by omega) (by omega))
  simp only [spanExtra,h3,ite_false] at hk
  obtain ⟨x,hx⟩ := cardPos (S:=A) (by omega)
  obtain ⟨y,hy⟩ := cardPos (hda x hx)
  obtain ⟨hxy,_,hy'⟩ := indAdj.mp hy
  obtain ⟨a,ha0⟩ := cardPos (S:=B) (by omega)
  obtain ⟨b,hb0⟩ := cardPos (hdb a ha0)
  obtain ⟨hedge,_,hb1⟩ := indAdj.mp hb0
  have hf (z : Fin n) (hz : B z) : free x y z :=
    ⟨fun h => hab _ hx (h ▸ hz),fun h => hab _ hy' (h ▸ hz)⟩
  have := fivePrice hr hm hk hd (ha _ hx) (ha _ hy') (hb _ ha0) (hb _ hb1)
    hxy hedge (hf _ ha0) (hf _ hb1)
  have ha2 := countCap R A
  have hb2 := countCap R B
  rw [ha'] at ha2
  rw [hb'] at hb2
  change _ ≤ 1 at ha2
  change _ ≤ 3 at hb2
  omega

theorem mustConnectFive (hr : Reserved c R u v (allV n))
    (h2 : 2 ∈ F) (ht : F.sum = 7) (hk : 8+spanExtra F ≤ UsesColors c)
    (hm : card (free u v)=5)
    (hd : ∀ z, free u v z → 1 ≤ degreeIn R (free u v) z)
    (hno : ¬HasRainbowCopy c F) : connected R (free u v) := by
  obtain ⟨x,hx⟩ := cardPos (S:=free u v) (by omega)
  obtain ⟨B,hb,hy⟩ := componentAt R hx
  have hle : 2 ≤ card B := by
    have hl := hd x hx
    rw [restrictDegree hb.1 (compClosed hb) hy] at hl
    have := degree_lt_card R hy
    omega
  have hl := componentSplit hb
  by_cases he : card B = 5
  · rw [←eqOfCard hb.1 (by omega)]
    exact hb.2.1
  obtain ⟨y,hs⟩ := cardPos (S:=diffV (free u v) B) (by omega)
  have h := hd y hs.1
  rw [restrictDegree (diff_in _ B) (diffClosed hb) hs] at h
  have h1 := degree_lt_card R hs
  apply False.elim
  by_cases h2b : card B = 2
  · exact disconnectedFive hr h2 ht hk hm hd hno hb.1 (diff_in _ _) (cutApart _ _) h2b (by omega) (compClosed hb) (diffClosed hb) hl.1
  exact disconnectedFive hr h2 ht hk hm hd hno (diff_in _ _) hb.1 (fun _ h h' => h.2 h') (by omega) (by omega)
    (diffClosed hb) (compClosed hb) (by rw [Nat.add_comm];exact hl.1)

end
end MixedForest
