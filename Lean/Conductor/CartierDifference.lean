module

public import Conductor.CartierHeight
import Mathlib.Tactic.Ring

/-! The height presentation requested on page 2 of OpenAI, Theorem A.
Group positive and negative tensor factors into two generated bundles.
Mathlib's Segre identity gives equality of heights without an O(1) loss. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.CartierAtlas

open AlgebraicGeometry CategoryTheory Graph Finset

variable {W : Scheme.{0}} {K : Type} [Field K] {I : Type} {n : ℕ}
  {A : CartierAtlas W K I n}

namespace System

variable {D : Type} [Fintype D] {C : D → Type}
  (L : ∀ d, A.System (C d))

def generator {B : Type} (S : A.System B) (i : I) : K := S.sectionValue (S.pivot i)

/-- Product sections, including the empty product for the trivial bundle. -/
def segre : A.System (∀ d, C d) where
  sectionValue c := ∏ d, (L d).sectionValue (c d)
  pivot i d := (L d).pivot i
  ne i := prod_ne_zero_iff.mpr fun d _ => (L d).ne i
  entry i c := ∏ d, (L d).entry i (c d)
  ratio i c := by simp only [map_prod,System.ratio,prod_div_distrib]

theorem segre_generator (i : I) :
    (segre L).generator i = ∏ d, (L d).generator i := rfl

theorem segre_height [∀ d, Finite (C d)] (P : rationalBase ⟶ W) :
    ((segre L).point P).logHeight = ∑ d, ((L d).point P).logHeight := by
  let p := A.liftPoint P
  have he : (segre L).vector p = fun c => ∏ d, (L d).vector p (c d) := by
    funext c
    simp only [vector,segre,map_prod]
  simp only [System.height_eq _ p,he]
  exact Height.logHeight_fun_prod_eq (fun d => (L d).vector_ne p)

end System

variable (A) in
/-- The difference of two line bundles with finite generating systems. -/
structure Difference where
  posIndex : Type
  negIndex : Type
  [posFinite : Finite posIndex]
  [negFinite : Finite negIndex]
  pos : A.System posIndex
  neg : A.System negIndex

attribute [instance] Difference.posFinite Difference.negFinite

def Difference.frame (L : A.Difference) (i : I) : K :=
  L.pos.generator i / L.neg.generator i

def Difference.height (L : A.Difference) (P : rationalBase ⟶ W) : ℝ :=
  (L.pos.point P).logHeight - (L.neg.point P).logHeight

/-- The positive frame times the dual negative frame on an overlap. -/
def Difference.transition (L : A.Difference) {T : Scheme.{0}} {i j : I}
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    Γ(T, ⊤)ˣ :=
  L.pos.changeFrame u v h / L.neg.changeFrame u v h

theorem Difference.transition_cocycle (L : A.Difference) {T : Scheme.{0}} {i j k : I}
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (w : T ⟶ A.Patch k)
    (h : u ≫ A.incl i = v ≫ A.incl j) (h' : v ≫ A.incl j = w ≫ A.incl k) :
    L.transition u v h * L.transition v w h' = L.transition u w (h.trans h') := by
  rw [transition,transition,transition,div_mul_div_comm,System.changeFrame_cocycle,
    System.changeFrame_cocycle]

namespace Presentation

variable {D : Type} [Fintype D] {C : D → Type} (L : A.Presentation D C)

/-- Use one slot per copy of each generated bundle. -/
abbrev Copies (m : D → ℕ) := Σ d, Fin (m d)

def positivePart (m : D → ℕ) : A.System (∀ a : Copies m, C a.1) :=
  System.segre (fun a : Copies m => L.family a.1)

theorem positivePart_frame (m : D → ℕ) (i : I) :
    (L.positivePart m).generator i = ∏ d, (L.family d).generator i ^ m d := by
  rw [positivePart,System.segre_generator,Fintype.prod_sigma]
  simp

theorem positivePart_transition (m : D → ℕ) {T : Scheme.{0}} {i j : I}
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    (L.positivePart m).changeFrame u v h = ∏ d, (L.family d).changeFrame u v h ^ m d := by
  apply Units.ext
  change A.read u (∏ a : Copies m, (L.family a.1).entry i ((L.family a.1).pivot j)) =
    Units.coeHom _ _
  rw [map_prod,Fintype.prod_sigma,map_prod]
  apply prod_congr rfl
  intro d _
  change (∏ _ : Fin (m d), A.read u ((L.family d).entry i ((L.family d).pivot j))) = _
  rw [prod_const,card_univ,Fintype.card_fin,map_pow]
  rfl

variable [∀ d, Finite (C d)]

theorem positivePart_height (m : D → ℕ) (P : rationalBase ⟶ W) :
    ((L.positivePart m).point P).logHeight =
      ∑ d, (m d : ℝ) * ((L.family d).point P).logHeight := by
  rw [positivePart,System.segre_height,Fintype.sum_sigma]
  apply sum_congr rfl
  intro d _
  change (∑ _ : Fin (m d), ((L.family d).point P).logHeight) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def difference : A.Difference where
  posIndex := ∀ a : Copies (fun d => (L.weight d).toNat), C a.1
  negIndex := ∀ a : Copies (fun d => (-L.weight d).toNat), C a.1
  pos := L.positivePart (fun d => (L.weight d).toNat)
  neg := L.positivePart (fun d => (-L.weight d).toNat)

theorem difference_frame (i : I) : L.difference.frame i = L.frame i := by
  rw [Difference.frame,difference]
  simp only [positivePart_frame,← prod_div_distrib,frame]
  apply prod_congr rfl
  intro d _
  let x := (L.family d).generator i
  have hx : x ≠ 0 := (L.family d).ne i
  change x ^ (L.weight d).toNat / x ^ (-L.weight d).toNat = x ^ L.weight d
  rw [← zpow_natCast,← zpow_natCast,← zpow_sub₀ hx]
  congr 1
  omega

theorem difference_transition {T : Scheme.{0}} {i j : I}
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    L.difference.transition u v h = L.transition u v h := by
  simp only [Difference.transition,difference,positivePart_transition,← prod_div_distrib,transition]
  apply prod_congr rfl
  intro d _
  rw [← zpow_natCast,← zpow_natCast,div_eq_mul_inv,← zpow_sub]
  congr 1
  omega

/-- Chart coefficients supplied by the section criterion are compatible
for the quotient of the two generating systems used in Theorem A. -/
theorem difference_section {s : K} (hs : A.Regular L.difference.frame s) :
    ∃ a : ∀ i, A.RingAt i, (∀ i, A.ρ i (a i) = s / L.difference.frame i) ∧
      ∀ {T : Scheme.{0}} {i j : I} (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
        (h : u ≫ A.incl i = v ≫ A.incl j),
        (L.difference.transition u v h : Γ(T, ⊤)) * A.read v (a j) = A.read u (a i) := by
  choose a ha using hs
  refine ⟨a,ha,fun u v h => ?_⟩
  simp only [difference_frame] at ha
  rw [difference_transition]
  exact L.section_glues _ _ (ha _) (ha _) u v h

theorem difference_height (P : rationalBase ⟶ W) :
    L.difference.height P = L.height P := by
  simp only [Difference.height,difference,positivePart_height,← sum_sub_distrib,height]
  apply sum_congr rfl
  intro d _
  have hw : ((L.weight d).toNat : ℤ) - ((-L.weight d).toNat : ℤ) = L.weight d := by omega
  have he := congrArg (fun a : ℤ => (a : ℝ)) hw
  simp only [Int.cast_sub,Int.cast_natCast] at he
  rw [← sub_mul,he]

end Presentation

end Conductor.Diagonal.CartierAtlas
