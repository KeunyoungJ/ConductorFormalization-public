module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor

/-- The integer coefficients of a short Weierstrass equation. -/
structure ShortModel where
  A : ℤ
  B : ℤ

namespace ShortModel

/-- The polynomial denoted by $F(A,B)$ in the conductor manuscript. -/
def F (E : ShortModel) : ℤ := 4 * E.A ^ 3 + 27 * E.B ^ 2

/-- The signed discriminant of the equation. -/
def equationDiscriminant (E : ShortModel) : ℤ := -16 * E.F

def IsNonsingular (E : ShortModel) : Prop := E.F ≠ 0

/-- Weighted primitivity of the two short Weierstrass coefficients. -/
def IsPrimitive (E : ShortModel) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ ((p : ℤ) ^ 4 ∣ E.A ∧ (p : ℤ) ^ 6 ∣ E.B)

/-- Naive height in the normalization of the conductor manuscript. -/
def height (E : ShortModel) : ℕ := max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2)

/-- Multiply the coefficients by the fourth and sixth powers of an integer. -/
def scale (E : ShortModel) (s : ℤ) : ShortModel := ⟨s ^ 4 * E.A, s ^ 6 * E.B⟩

theorem F_scale (E : ShortModel) (s : ℤ) : (E.scale s).F = s ^ 12 * E.F := by
  unfold F scale
  ring

theorem equationDiscriminant_scale (E : ShortModel) (s : ℤ) :
    (E.scale s).equationDiscriminant = s ^ 12 * E.equationDiscriminant := by
  unfold equationDiscriminant
  rw [F_scale]
  ring

end ShortModel

end Conductor
