import MixedForest.PackedPrice

/-! # An integral comparison using the two palette prices -/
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


def retainR (q : Nat) := (q+5)/6
def retainP (q : Nat) := (q+1)/2+retainR q+1
def siteBonus (q : Nat) := if q=5 then 0 else 1
def saving (w : Nat) := if 9≤w then 2 else if w=8 then 1 else 0

def shellTest (b q D k s η z Δ : Nat) :=
    b*(k+2*s*(k+2)+6*q+Δ)+D*(b*b+2*q*b+q*(q+1))
      < b*(k*k+10+s*(s+1)+2*(z+2*D))+D*(3*b+2*η)

variable {s Δ : Nat}

theorem broadShell (hq : 9≤q) (hb : 2*q≤b+1)
    (hk : k=2*b+q+1) (hs : s=b+q/2) (hd : D+q=b+1)
    (hΔ : 9*Δ≤(2*q+4)*(2*q+1)) : shellTest b q D k s η 1 Δ := by
  have h₁ := Nat.mul_le_mul_left b hΔ
  clear hΔ
  have h₂ : 2*q-1≤b := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₂
  have he : q=2*(q/2) ∨ q=2*(q/2)+1 := by omega
  generalize ht : q/2=t at *
  unfold shellTest
  rcases he with he|he
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 5≤t by omega)
    simp only [show q=10+2*i by omega,show b=19+4*i+j by omega,show D=10+2*i+j by omega,
        show k=49+10*i+2*j by omega,show s=24+5*i+j by omega] at h₁ ⊢
    grind
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 4≤t by omega)
  simp only [show q=9+2*i by omega,show b=17+4*i+j by omega,show D=9+2*i+j by omega,
        show k=44+10*i+2*j by omega,show s=21+5*i+j by omega] at h₁ ⊢
  grind

theorem shellComparison (hq : 5≤q) (hb : 2*q≤b+1) (hp : b+1=2*q → η=1)
    (hk : k=2*b+q+1) (hs : s=b+q/2) (hd : D+q=b+1) :
    shellTest b q D k s η (siteBonus q) (2*chooseTwo (retainP q-1)) := by
  by_cases hw : 9≤q
  · rw [siteBonus,ite_eq_right (by omega : q≠5)]
    apply broadShell hw hb hk hs hd
    have hT : 3*(retainP q-1)≤2*q+4 := by unfold retainP retainR;omega
    have hZ := Nat.mul_le_mul hT (show 3*(retainP q-1-1)≤2*q+1 by omega)
    rw [show 2*chooseTwo (retainP q-1)=(retainP q-1)*(retainP q-1-1) by
      have := twiceChoose (retainP q-1);rw [Nat.mul_sub,Nat.mul_one];omega]
    grind
  have he : q=5 ∨ q=6 ∨ q=7 ∨ q=8 := by omega
  subst k s
  rcases he with he|he|he|he <;> subst q
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 9≤b by omega)
    rw [show D=5+i by omega]
    simp [shellTest,siteBonus,retainP,retainR,chooseTwo]
    grind
  · by_cases hu : b=11
    · subst b;rw [hp rfl,show D=6 by omega];unfold shellTest;decide
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 12≤b by omega)
    rw [show D=7+i by omega]
    simp [shellTest,siteBonus,retainP,retainR,chooseTwo]
    grind
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 13≤b by omega)
    rw [show D=7+i by omega]
    simp [shellTest,siteBonus,retainP,retainR,chooseTwo]
    grind
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤b by omega)
  rw [show D=8+i by omega]
  simp [shellTest,siteBonus,retainP,retainR,chooseTwo]
  grind


def edgeWidth (q b η : Nat) :=
  b*b+(2*q-3)*b+(q*(q+1)-2*η)

theorem edgeWidth_eq (hq : 5≤q) (he : η≤1) :
    edgeWidth q b η + 3*b+2*η=b*b+2*q*b+q*(q+1) := by
  have hh := Nat.mul_le_mul hq (show 6≤q+1 by omega)
  unfold edgeWidth
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right b (show 3≤2*q by omega)
  omega

theorem edgeWidth_cost (hq : 5≤q) (he : η≤1)
    (hn : n=2*b+q+3+w) (hk : k=2*b+q+1) :
    2*splitValue n b+2*η+edgeWidth q b η=2*chooseTwo k+2*b*w := by
  have h₀ := edgeWidth_eq (b:=b) hq he
  have h₁ := splitExact (show b≤n by omega)
  have := twiceChoose (b+1)
  have := twiceChoose k
  subst k n;grind

theorem edgeWidth_floor (hq : 5≤q) (hb : 2*q≤b+1) (he : η≤1) :
    18*b≤edgeWidth q b η := by
  have h := edgeWidth_eq (b:=b) hq he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 9+2*i≤b by omega)
  grind

theorem retainComparison (hq : 5≤q) (hb : 2*q≤b+1) (hp : b+1=2*q → η=1)
    (hk : k=2*b+q+1) (hs : s=b+q/2) (hd : D+q=b+1)
    (he : η≤1) (hn : n=2*b+q+3+w)
    (hl : chooseTwo k+2≤E) (hr : splitValue n b+2+η≤E) :
    splitValue (k+2) s+3*(q-1)+D*w+chooseTwo (retainP q-1) <
      E+saving w*D+siteBonus q := by
  obtain ⟨ξ,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hw := edgeWidth_cost hq he hn hk
  have h₁ : 2*b*w+4*b≤edgeWidth q b η+2*ξ+2*b*saving w := by
    by_cases hu : 9≤w
    · rw [saving,ite_eq_left hu];omega
    have := edgeWidth_floor hq hb he
    rw [saving,ite_eq_right hu]
    split
    · subst w;omega
    have := Nat.mul_le_mul_left (2*b) (show w≤7 by omega)
    omega
  have hc := shellComparison hq hb hp hk hs hd
  have h₂ := edgeWidth_eq (b:=b) hq he
  have h₃ := Nat.mul_le_mul_left D h₁
  have h₄ := Nat.mul_le_mul_right ξ (show D≤b by omega)
  have h₅ := congrArg (D*·) h₂
  have h₆ := splitExact (show s≤k+2 by omega)
  have h₇ := twiceChoose (s+1)
  have h₈ := twiceChoose k
  have h₉ : 3*(q-1)+3=3*q := by omega
  have h₁₀ := congrArg (b*·) h₆
  have h₁₁ := congrArg (b*·) h₇
  have h₁₂ := congrArg (b*·) h₈
  have h₁₃ := congrArg (b*·) h₉
  unfold shellTest at hc
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  grind

end
end MixedForest
