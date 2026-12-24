import MixedForest.SoleRows

/-! # Orienting a longest cycle and rotating its arcs -/
namespace MixedForest
open EvenForest Classical
noncomputable section
variable {n m k : Nat} {F J : List Nat} {c : Coloring n} {S : VSet n}
variable {G H R : Graph n} {u v x y : Fin n} {T : VSet n}

open EvenForest.CycleBound
variable {A B L U W X Y : VSet n} {i j t : Nat} {a b z p q : Fin n}


variable {P Q C L R₁ : WalkList n} {f : Fin n → Fin n}

def shift : WalkList n → WalkList n
  | [] => []
  | x::P => P++[x]

theorem shiftPerm (P : WalkList n) : P.Perm (shift P) := by
  cases P with
  | nil => exact List.Perm.refl _
  | cons x P => exact List.perm_append_comm (l₁:=[x]) (l₂:=P)

theorem nodupAssign (hp : P.Nodup) (h : P.length=Q.length) :
    ∃ f : Fin n → Fin n, P.map f=Q := by
  induction P generalizing Q with
  | nil =>
    have : Q=[] := by simpa using h.symm
    exact ⟨id,this.symm⟩
  | cons x P ih =>
    cases Q with
    | nil => simp at h
    | cons y Q =>
      obtain ⟨g,hg⟩ := ih (List.nodup_cons.mp hp).2 (by simpa using h)
      let f := fun v => if v=x then y else g v
      have hf : P.map f=P.map g := by
        apply List.map_inj_left.mpr
        intro v hv
        have : v≠x := fun h => (List.nodup_cons.mp hp).1 (h ▸ hv)
        simp [f,this]
      exact ⟨f,by rw [List.map_cons,hf,hg];simp [f]⟩

theorem nodupInject (hp : (P.map f).Nodup) (hx : x∈P) (hy : y∈P)
    (h : f x=f y) : x=y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have hh : i=j := hp.getElem_inj.mp (by simpa using h :
    (P.map f)[i]'(by simpa) = (P.map f)[j]'(by simpa))
  subst j;rfl

theorem spinMap (h : (L++R₁).map f=shift (L++R₁)) :
    (R₁++L).map f=shift (R₁++L) := by
  cases L with
  | nil => simpa using h
  | cons u L =>
    cases R₁ with
    | nil => simpa using h
    | cons v R₁ =>
      have hh : (u::L).map f ++ (v::R₁).map f = (L++[v])++(R₁++[u]) := by
        simpa [shift] using h
      obtain ⟨ha,hb⟩ := List.append_inj hh (by simp)
      rw [List.map_append,ha,hb]
      simp [shift]

theorem spinCycle (h : cycleOn G S (L++R₁)) : cycleOn G S (R₁++L) := by
  by_cases hl : L=[]
  · subst L;simpa using h
  by_cases hr : R₁=[]
  · subst R₁;simpa using h
  have hp := List.getLast?_eq_some_getLast hl
  have hq := List.head?_eq_some_head hr
  obtain ⟨hP,hx,hy⟩ := rotateCut (allCycle h) hp hq
  have he : (R₁++L).Perm (L++R₁) := List.perm_append_comm
  have hv : pathOn G S (R₁++L) := ⟨hP.1,hP.2.1,fun _ h' => h.2.2.1 _ (he.mem_iff.mp h'),hP.2.2.2⟩
  exact kpClose hv hx hy (dcBoundary (dcOpen h).1 hp hq) (by rw [he.length_eq];exact h.1)

structure Orbit (G : Graph n) (S : VSet n) (C : WalkList n) (f : Fin n → Fin n) : Prop where
  best : longestCycle G S C
  next : C.map f=shift C

theorem oriented (h : longestCycle G S C) : ∃ f, Orbit G S C f := by
  obtain ⟨f,hf⟩ := nodupAssign h.1.2.1 (shiftPerm C).length_eq
  exact ⟨f,h,hf⟩

theorem Orbit.spin (h : Orbit G S (L++R₁) f) : Orbit G S (R₁++L) f :=
  ⟨⟨spinCycle h.best.1,fun P hp => by have := h.best.2 P hp;simpa [Nat.add_comm L.length] using this⟩,
    spinMap h.next⟩

theorem Orbit.top (h : Orbit G S C f) (ha : a∈C) :
    ∃ R₁, Orbit G S (a::R₁) f ∧ C.Perm (a::R₁) := by
  obtain ⟨L,R₁,rfl⟩ := List.mem_iff_append.mp ha
  exact ⟨R₁++L,h.spin,List.perm_append_comm (l₁:=L) (l₂:=a::R₁)⟩

theorem Orbit.inject (h : Orbit G S C f) (hx : x∈C) (hy : y∈C) (he : f x=f y) :
    x=y := nodupInject (by rw [h.next];exact (shiftPerm C).nodup h.best.1.2.1) hx hy he

theorem Orbit.step (h : Orbit G S C f) (hx : x∈C) : f x∈C := by
  apply (shiftPerm C).mem_iff.mpr
  rw [←h.next];exact List.mem_map.mpr ⟨x,hx,rfl⟩

theorem Orbit.fromHead (h : Orbit G S (a::b::C) f) : f a=b := by
  have := h.next
  simp [shift] at this;exact this.1

theorem Orbit.insideStep (h : Orbit G S (L++a::b::C) f) : f a=b := h.spin.fromHead

theorem Orbit.beside (h : Orbit G S C f) (hx : x∈C) : adj G x (f x) := by
  obtain ⟨R,hR,_⟩ := h.top hx
  cases R with
  | nil => have := hR.best.1.1;simp at this
  | cons b R =>
    rw [hR.fromHead]
    exact indexAdj (i:=0) (dcOpen hR.best.1).1.2.2.2 hR.best.1.2.1 rfl rfl


/-- The two directions in EvenForest.dcArc, with no even-order restriction. -/
theorem lengthArc (hn : circBelow G S k) (hc : cycleOn G S (a::C))
    (hl : C.length+2 = k) (hB : pathOn G S Q)
    (hd : apart (verts Q) (verts (a::C))) (hx : Q.head? = some x) (hy : Q.getLast? = some y)
    (hax : adj G x a) {i : Nat} (hi : C[i]? = some b) (hyb : adj G y b) :
    Q.length ≤ i ∧ i+Q.length < C.length := by
  have hlim := (List.getElem?_eq_some_iff.mp hi).choose
  have hpos := List.length_pos_iff.mpr hB.1
  obtain ⟨hpath,hedge⟩ := dcOpen hc
  have hC := kpRight (A := [a]) (B := C) hpath (by intro h;simp [h] at hi)
  have hd' : pathOn G S (C.drop i) :=
    kpRight (A := C.take i) (by rw [List.take_append_drop];exact hC)
      (by intro h;have := congrArg List.length h;simp at this;omega)
  have ht : pathOn G S (a::C.take (i+1)) :=
    vinePrefix (Q := C.drop (i+1)) (by rw [List.cons_append,List.take_append_drop];exact hpath) (by simp)
  have hdH : (C.drop i).head? = some b := by rw [List.head?_drop,hi]
  have htL : (a::C.take (i+1)).getLast? = some b := by
    rw [List.getLast?_cons_of_ne_nil (show C.take (i+1) ≠ [] by intro he; have := congrArg List.length he;simp only [List.length_take,List.length_nil] at this;omega),
      List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),Nat.add_sub_cancel,
      List.getElem?_take_of_lt (by omega),hi]
  have ha := hpath.2.2.1 _ (show a ∈ a::C by simp)
  have h1 := pathPrepend hB hx (adjSym hax) ha (fun h => hd _ h (by simp [verts]))
  have hj := kpJoin h1 hd' (by rw [List.getLast?_cons_of_ne_nil hB.1,hy]) hdH hyb
    (by
      intro z hz hz'
      have hm := (List.drop_sublist _ _).subset hz'
      rcases List.mem_cons.mp hz with rfl|h
      · exact (List.nodup_cons.mp hc.2.1).1 hm
      exact hd _ h (List.mem_cons_of_mem _ hm))
  have hk := kpJoin ht (pathReverse hB) htL (by rw [List.head?_reverse,hy]) (adjSym hyb)
    (by
      intro z hz hz'
      apply hd z (List.mem_reverse.mp hz')
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right List.mem_of_mem_take))
  have hdL := List.getLast?_eq_some_getLast hd'.1
  have hh := hedge a ((C.drop i).getLast hd'.1) rfl (by
    have he : a::C = (a::C.take i) ++ C.drop i := by simp
    conv => lhs;arg 1;rw [he]
    rw [List.getLast?_append,hdL];rfl)
  have hlen : (C.drop i).length = C.length - i := by simp
  have ha1 := hn _ (kpClose hj (u := a) rfl (by rw [List.getLast?_append,hdL];rfl)
    hh (by simp only [List.length_append,List.length_cons,hlen];omega))
  have ha2 := hn _ (kpClose hk (u := a) (v := x) rfl
    (by rw [List.getLast?_append,List.getLast?_reverse,hx];rfl)
    hax (by simp only [List.length_append,List.length_cons,List.length_reverse,List.length_take];omega))
  simp only [List.length_append,List.length_cons,List.length_take,List.length_reverse,hlen] at ha1 ha2
  omega


theorem Orbit.arc (h : Orbit G S (a::C) f) (hp : pathOn G S Q)
    (hd : apart (verts Q) (verts (a::C))) (hx : Q.head? = some x) (hy : Q.getLast? = some y)
    (hax : adj G x a) {i : Nat} (hi : C[i]? = some b) (hyb : adj G y b) :
    Q.length ≤ i ∧ i+Q.length < C.length := by
  have hn : circBelow G S (C.length+2) := by
    intro P hP;have := h.best.2 P hP;rw [List.length_cons] at this;omega
  exact lengthArc hn h.best.1 rfl hp hd hx hy hax hi hyb

theorem Orbit.distinct (h : Orbit G S C f) (ha : a∈C) (hp : pathOn G S Q)
    (hd : apart (verts Q) (verts C)) (hx : Q.head?=some x) (hy : Q.getLast?=some y)
    (hm : adj G x a) (hl : 4≤C.length) :
    ¬adj G y (f a) ∧ (2≤Q.length → ¬adj G y (f (f a))) ∧
      (3≤Q.length → ¬adj G y (f (f (f a)))) := by
  obtain ⟨R,hR,he⟩ := h.top ha
  have ht := he.length_eq
  rcases R with _|⟨u,_|⟨v,_|⟨w,T⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at ht <;> try omega
  have hh {b} {i : Nat} (hi : (u::v::w::T)[i]?=some b) :=
    hR.arc hp (fun _ h k => hd _ h (he.mem_iff.mpr k)) hx hy hm hi
  have h₂ : f u = v := hR.insideStep (L:=[a]) (C:=w::T)
  have h₃ : f v = w := hR.insideStep (L:=[a,u]) (C:=T)
  rw [hR.fromHead,h₂,h₃]
  have := List.length_pos_iff.mpr hp.1
  exact ⟨fun h => by have := (hh (i:=0) rfl h).1;omega,
    fun _ h => by have := (hh (i:=1) rfl h).1;omega, fun _ h => by have := (hh (i:=2) rfl h).1;omega⟩

end
end MixedForest
