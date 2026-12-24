import MixedForest.FiveRows

/-! # Two triples and a genuine matching edge -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


theorem findP3 (hs : card S=3) (he : 2 ≤ countIn G S) : hasPath G S 3 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,x,hx,hi,hj,hl,hk⟩ := pathIndex (G:=G) (S:=S) (by omega) (by rw [hs];exact hn)
  rw [hs,show i=1 by omega] at hk
  change _ ≤ 1 at hk
  omega

theorem triplesPrice (hr : rep c R) (huv : adj R u v) (h2 : 2 ∈ F) (h3 : 3 ∈ F)
    (hs : F.sum=8) (ha : inside A (free u v)) (hb : inside B (free u v))
    (hd : apart A B) (ht : card A=3) (ht' : card B=3)
    (he : 2 ≤ countIn R A) (he' : 2 ≤ countIn R B) :
    HasRainbowCopy c F := by
  obtain ⟨P,hP,hl⟩ := findP3 ht he
  obtain ⟨Q,hQ,hk⟩ := findP3 ht' he'
  exact threePack hr huv (pathWiden hP ha) (pathWiden hQ hb)
    (fun _ h h' => hd _ (hP.2.2.1 _ h) (hQ.2.2.1 _ h')) h2 h3 (by decide) hl (by omega)

theorem trianglesPrice (hr : rep c R) (huv : u ≠ v) (h2 : 2 ∈ F) (h3 : 3 ∈ F)
    (hs : F.sum=8) (ha : inside A (free u v)) (hb : inside B (free u v))
    (hd : apart A B) (ht : card A=3) (ht' : card B=3)
    (he : 3 ≤ countIn R A) (he' : 3 ≤ countIn R B) :
    HasRainbowCopy c F := by
  obtain ⟨e,heq⟩ := getEdge huv
  have h1 : adj (swapIn c R e) u v := ⟨e,heq,.inl rfl⟩
  have hleft : countIn R A ≤ countIn (swapIn c R e) A + 1 :=
    swapSize hr.1 (endsIn A) e
  have hright : countIn R B ≤ countIn (swapIn c R e) B + 1 :=
    swapSize hr.1 (endsIn B) e
  exact triplesPrice (exchange hr e) h1 h2 h3 hs ha hb hd ht ht' (by omega) (by omega)

theorem twoDegree (hx : S x) (hy : S y) (hz : S z) (hxy : adj G x y) (hxz : adj G x z)
    (hne : y ≠ z) : 2 ≤ degreeIn G S x := by
  have := removeOneCard (x:=y) (X:=neighbors (induced G S) x)
    (indAdj.mpr ⟨hxy,hx,hy⟩)
  have h : 0 < card (without (neighbors (induced G S) x) y) :=
    List.length_pos_of_mem ((vertexMem (v:=z)).mpr ⟨indAdj.mpr ⟨hxz,hx,hz⟩,hne.symm⟩)
  unfold degreeIn deg
  omega

theorem tripodPrice (hx : S x) (hy : S y) (hz : S z) (hxy : adj G x y) (hxz : adj G x z)
    (hne : y ≠ z) : 2 ≤ countIn G S := by
  have := twoDegree hx hy hz hxy hxz hne
  rw [eraseCount G S x]
  omega

theorem trianglePrice (hx : S x) (hy : S y) (hz : S z)
    (hxy : adj G x y) (hxz : adj G x z) (hyz : adj G y z) :
    3 ≤ countIn G S := by
  have h1 := twoDegree hx hy hz hxy hxz (adjNe hyz)
  have h2 := edgePos (S:=without S x) hyz ⟨hy,(adjNe hxy).symm⟩ ⟨hz,(adjNe hxz).symm⟩
  rw [eraseCount G S x]
  omega

theorem spanEightMin (h : IsMixed F) (h2 : 2 ∈ F) (h3 : 3 ∈ F) (hs : F.sum=8)
    (hr : Reserved c R u v (allV n)) (hm : card (free u v)=6)
    (hd : ∀ x, free u v x → 2 ≤ degreeIn R (free u v) x) :
    HasRainbowCopy c F := by
  by_cases he : 6 < countIn R (free u v)
  · exact spanningMin (i:=3) h h2 hs hr.full hr.pair hm (by decide) hd he
  obtain ⟨x,hx⟩ := cardPos (S:=free u v) (by omega)
  obtain ⟨y,z,hy,hz,hyz⟩ := twoVerts (hd x hx)
  obtain ⟨hxy,_,hy'⟩ := indAdj.mp hy
  obtain ⟨hxz,_,hz'⟩ := indAdj.mp hz
  let A := verts [x,y,z]
  have ha : inside A (free u v) := by intro i hi;simp [A,verts] at hi;grind
  have hA : card A=3 := by
    unfold A;rw [cardList (by simp [adjNe hxy,adjNe hxz,hyz])];rfl
  have he' := tripodPrice (S:=A) (by simp [A,verts]) (by simp [A,verts])
    (by simp [A,verts]) hxy hxz hyz
  have h1 := cardSubtract ha
  have h2' := minCharge (G:=R) (k:=2) (diff_in (free u v) A) (fun i hi => hd _ hi.1)
  rw [diff_diff ha] at h2'
  exact triplesPrice hr.full hr.pair h2 h3 hs ha (diff_in _ _) (cutApart _ _)
    hA (by omega) he' (by omega)

theorem spanEightIsolated (hr : Reserved c R u v (allV n)) (hs : card (free u v)=6)
    (h2 : 2 ∈ F) (h3 : 3 ∈ F) (ht : F.sum = 8) (hk : 12 ≤ UsesColors c)
    (hx : free u v x) (hd : degreeIn R (free u v) x=0) :
    HasRainbowCopy c F := by
  let S := without (free u v) x
  have ho : OutsideThree S u v x := by
    refine ⟨adjNe hr.pair,hx.2.symm,hx.1,?_⟩
    intro y;unfold S without free;grind
  have hl : card S=5 := by have := removeOneCard hx;unfold S;omega
  have he := hr.price trivial hx
  rw [eraseCount R (free u v) x] at he
  apply fourWithThree hr.full hr.pair h2 h3 (by omega) (by omega) ho
  · rw [hl];change 10+3 ≤ countIn R (without (free u v) x)+5;omega
  rw [hl];exact hk

end
end MixedForest
