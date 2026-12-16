module

public import Conductor.Ratio
public import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Conductor.ShortModel

private theorem factorization_four_mul_cube (n p : ℕ) (hn : n ≠ 0) :
    (4 * n ^ 3).factorization p = (if p = 2 then 2 else 0) + 3 * n.factorization p := by
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hn), Nat.factorization_pow,
    show (4 : ℕ) = 2 ^ 2 by decide, (show Nat.Prime 2 by decide).factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

private theorem factorization_twentySeven_mul_square (n p : ℕ) (hn : n ≠ 0) :
    (27 * n ^ 2).factorization p = (if p = 3 then 3 else 0) + 2 * n.factorization p := by
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hn), Nat.factorization_pow,
    show (27 : ℕ) = 3 ^ 3 by decide, (show Nat.Prime 3 by decide).factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

private theorem pow_dvd_iff_le_factorization {p : ℕ} (hp : Nat.Prime p)
    {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ z ↔ k ≤ z.natAbs.factorization p := by
  rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)]

private theorem primitive_factorization_bounds (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {p : ℕ} (hp : Nat.Prime p) :
    ¬ (4 ≤ E.A.natAbs.factorization p ∧ 6 ≤ E.B.natAbs.factorization p) := by
  simpa only [pow_dvd_iff_le_factorization hp hA, pow_dvd_iff_le_factorization hp hB]
    using hE p hp

/-- The valuation of the content, including the constants at 2 and 3. -/
theorem factorization_content (E : ShortModel) (hA : E.A ≠ 0) (hB : E.B ≠ 0) (p : ℕ) :
    E.content.factorization p =
      min ((if p = 2 then 2 else 0) + 3 * E.A.natAbs.factorization p)
        ((if p = 3 then 3 else 0) + 2 * E.B.natAbs.factorization p) := by
  have hA0 := Int.natAbs_ne_zero.mpr hA
  have hB0 := Int.natAbs_ne_zero.mpr hB
  rw [content, Nat.factorization_gcd (mul_ne_zero (by decide) (pow_ne_zero _ hA0))
    (mul_ne_zero (by decide) (pow_ne_zero _ hB0))]
  simp only [Finsupp.inf_apply, factorization_four_mul_cube _ _ hA0,
    factorization_twentySeven_mul_square _ _ hB0]

theorem factorization_content_of_five_le (E : ShortModel) (hA : E.A ≠ 0) (hB : E.B ≠ 0)
    {p : ℕ} (hp : 5 ≤ p) :
    E.content.factorization p = min (3 * E.A.natAbs.factorization p)
      (2 * E.B.natAbs.factorization p) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  simp only [E.factorization_content hA hB, hp2, hp3, ite_false, zero_add]

/-- The primitive-model valuation bound in the proof of the height moment. -/
theorem factorization_content_le_of_five_le (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    E.content.factorization p ≤ E.A.natAbs.factorization p + E.B.natAbs.factorization p + 1 := by
  rw [E.factorization_content_of_five_le hA hB hp5]
  have hprimitive := E.primitive_factorization_bounds hE hA hB hp
  omega

theorem factorization_content_le_of_two_or_three (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {p : ℕ} (hp : p = 2 ∨ p = 3) :
    E.content.factorization p ≤ 13 := by
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> decide
  have hprimitive := E.primitive_factorization_bounds hE hA hB hprime
  rw [E.factorization_content hA hB]
  rcases hp with rfl | rfl <;> norm_num <;> omega

theorem factorization_eq_of_equal_monomial_factorizations (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (heq : (4 * E.A.natAbs ^ 3).factorization p = (27 * E.B.natAbs ^ 2).factorization p) :
    (E.A.natAbs.factorization p = 0 ∧ E.B.natAbs.factorization p = 0) ∨
      (E.A.natAbs.factorization p = 2 ∧ E.B.natAbs.factorization p = 3) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  simp only [factorization_four_mul_cube _ _ (Int.natAbs_ne_zero.mpr hA),
    factorization_twentySeven_mul_square _ _ (Int.natAbs_ne_zero.mpr hB),
    hp2, hp3, ite_false, zero_add] at heq
  have hprimitive := E.primitive_factorization_bounds hE hA hB hp
  omega

end Conductor.ShortModel
