import MixedForest.BanRoof

/-! # Four distinct vertices using at most one color from the cut -/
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


variable {V O K Y₀ : VSet n} {σ τ : Nat}

variable {δ t₀ t₁ t₂ t₃ cap : Nat} {Φ : VSet n → Nat} {ω : Fin n → Nat}

variable {κ s P₀ Q₀ : Nat}
variable {h0 π g0 ν α β γ k₀ : Nat}

def Shield (c : Coloring n) (G : Graph n) (A : VSet n) (a : Nat) :=
  ∀ {i y},A i → adj G i y → col c i y ≠ a

def AllowedShade (c : Coloring n) (G : Graph n) (A : VSet n) (a m : Nat) :=
  m=a ∨ Shield c G A m

def Hook (G : Graph n) (A : VSet n) (u : Fin n) :=
  ∃i,A i ∧ adj G i u

theorem apartShade (hr : rainbow c G) (he : adj G x y) (hf : adj G u v)
    (hn : x≠u) (hm : x≠v) : col c x y≠col c u v := by
  obtain ⟨e,h,h'⟩ := hf
  have hv := absentAway hr he (S:=fun i => x≠i) (fun h => h rfl) h' (edgeEnds h hn hm)
  rw [eqCol c h] at hv;exact Ne.symm hv

theorem Shield.onEdge (hr : rainbow c G) (he : adj G x y)
    (hx : ¬A x) (hy : ¬A y) : Shield c G A (col c x y) :=
  fun hi h => apartShade hr h he (fun e => hx (e ▸ hi)) (fun e => hy (e ▸ hi))

theorem AllowedShade.avoid (hh : AllowedShade c G A a m) (hi : A i)
    (he : adj G i j) (hn : col c i j≠a) : col c i j≠m :=
  hh.elim (fun e => e.symm ▸ hn) (fun h => h hi he)

theorem Hooks.distinct (hr : rainbow c G) (hx : ¬A x) (_hy : ¬A y)
    (hn : x≠y) (h₁ : Hook G A x) (h₂ : Hook G A y) (a : Nat) :
    (∃i,A i ∧ adj G i x ∧ col c i x≠a) ∨ ∃i,A i ∧ adj G i y ∧ col c i y≠a := by
  obtain ⟨i,hi,he⟩ := h₁
  obtain ⟨j,hj,hf⟩ := h₂
  by_cases hm : col c i x≠a
  · exact .inl ⟨_,hi,he,hm⟩
  have h' := apartShade hr (adjSym he) hf (fun e => hx (e.symm ▸ hj)) hn
  rw [colSym c x i] at h'
  exact .inr ⟨_,hj,hf,by intro h;exact hm (fun h'' => h' (h''.trans h.symm))⟩

namespace ChoiceRoof
variable (h : ChoiceRoof c F q b η 𝒯 G C R S W x f d A I B w L r)
include h

theorem vivid : rainbow c G := rainbowSub h.lift.full.1 h.lift.lift

theorem closingFour (hu : gapRows C A I B u) (hv : gapRows C A I B v)
    (hi : gapRows C A I B i) (hj : gapRows C A I B j)
    (hd : [u,v,i,j].Nodup) (hc : [col c u v,col c v i,col c i j].Nodup)
    (h₁ : AllowedShade c G A a (col c u v)) (h₂ : AllowedShade c G A a (col c v i))
    (h₃ : AllowedShade c G A a (col c i j))
    (ht : ∃z,A z ∧ adj G z j ∧ col c z j≠a) : False := by
  obtain ⟨H,hH,hp,hkeep⟩ := prescribe h.lift.full (L:=[(u,v),(v,i),(i,j)])
    (by simp at hd;simp;grind) (by simpa only [List.map_cons,List.map_nil,shade] using hc)
  have hk {z y} (hz : A z) (he : adj G z y) (hn : col c z y≠a) : adj H z y := by
    have ha := h₁.avoid hz he hn
    have hb := h₂.avoid hz he hn
    have hh := h₃.avoid hz he hn
    obtain ⟨e,he,he'⟩ := he
    exact ⟨e,he,hkeep _ ⟨h.lift.lift _ he',by simp [shade,eqCol c he,ha,hb,hh]⟩⟩
  apply h.changedFour (a:=a) hH
  · rintro z y hz ⟨e,he,hg,hd⟩
    exact hk hz ⟨e,he,hg⟩ (by rw [←eqCol c he];simpa using hd)
  obtain ⟨z,hz,hj',hne⟩ := ht
  simp at hd
  exact .four (path4 hu hv hi hj (hp (u,v) (by simp)) (hp (v,i) (by simp)) (hp (i,j) (by simp))
    hd.1.2.1 hd.1.2.2 hd.2.1.2) rfl rfl (adjSym (hk hz hj' hne)) hz trivial

theorem shielded (hu : gapRows C A I B u) (hv : gapRows C A I B v)
    (he : adj G u v) : Shield c G A (col c u v) :=
  Shield.onEdge h.vivid he (gapOff _ hu) (gapOff _ hv)

theorem paidFour (hu : gapRows C A I B u) (hv : gapRows C A I B v)
    (hi : gapRows C A I B i) (hj : gapRows C A I B j)
    (hd : [u,v,i,j].Nodup) (hc : [col c u v,col c v i,col c i j].Nodup)
    (h₁ : AllowedShade c G A a (col c u v)) (h₂ : AllowedShade c G A a (col c v i))
    (h₃ : AllowedShade c G A a (col c i j))
    (ht : Hook G A u) (ht' : Hook G A j) : False := by
  rcases Hooks.distinct h.vivid (gapOff _ hu) (gapOff _ hj) (by simp at hd;grind) ht ht' a with hs|hs
  · apply h.closingFour (a:=a) hj hi hv hu _ _ _ _ _ hs
    · simp at hd;simp;grind
    · rw [colSym c j i,colSym c i v,colSym c v u];simp at hc;simp;grind
    · rwa [colSym c j i]
    · rwa [colSym c i v]
    · rwa [colSym c v u]
  exact h.closingFour hu hv hi hj hd hc h₁ h₂ h₃ hs

theorem protectedFour (hu : gapRows C A I B u) (hv : gapRows C A I B v)
    (hi : gapRows C A I B i) (hj : gapRows C A I B j)
    (hd : [u,v,i,j].Nodup) (hc : [col c u v,col c v i,col c i j].Nodup)
    (h₁ : Shield c G A (col c u v)) (h₂ : Shield c G A (col c v i))
    (h₃ : Shield c G A (col c i j)) (ht : Hook G A j) : False := by
  obtain ⟨z,hz,he⟩ := ht
  exact h.closingFour (a:=col c i j) hu hv hi hj hd hc (.inr h₁) (.inr h₂) (.inr h₃)
    ⟨_,hz,he,h₃ hz he⟩

theorem blockedLink (hu : gapRows C A I B u) (hv : gapRows C A I B v)
    (hi : gapRows C A I B i) (hj : gapRows C A I B j)
    (hd : [u,v,i,j].Nodup) (h₁ : adj G u v) (h₂ : adj G i j)
    (ht : Hook G A u) (ht' : Hook G A j) :
    col c v i=col c u v ∨ col c v i=col c i j := by
  apply Classical.byContradiction;intro he
  have hh := apartShade h.vivid h₁ h₂ (by simp at hd;grind) (by simp at hd;grind)
  exact h.paidFour (a:=col c v i) hu hv hi hj hd (by simp;grind)
    (.inr (h.shielded hu hv h₁)) (.inl rfl) (.inr (h.shielded hi hj h₂)) ht ht'

end ChoiceRoof

end
end MixedForest
