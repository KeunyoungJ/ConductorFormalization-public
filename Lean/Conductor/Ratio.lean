module

public import Conductor.ShortModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor

/-- The multiplicative height of a rational number in lowest terms. -/
def ratHeight (u : ℚ) : ℕ := max u.num.natAbs u.den

theorem ratHeight_pos (u : ℚ) : 0 < ratHeight u :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero u.den_nz) (le_max_right _ _)

namespace ShortModel

/-- The parameter `u` used to separate the ratio from the twist. -/
def ratio (E : ShortModel) : ℚ := -4 * (E.A : ℚ) ^ 3 / (27 * (E.B : ℚ) ^ 2)

/-- The common factor removed when the ratio is written in lowest terms. -/
def content (E : ShortModel) : ℕ := Nat.gcd (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2)

private theorem ratio_denominator_ne_zero (E : ShortModel) (hB : E.B ≠ 0) :
    27 * E.B.natAbs ^ 2 ≠ 0 :=
  mul_ne_zero (by decide) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hB))

theorem content_pos (E : ShortModel) (hB : E.B ≠ 0) : 0 < E.content :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (E.ratio_denominator_ne_zero hB))

theorem content_dvd_numerator (E : ShortModel) : E.content ∣ 4 * E.A.natAbs ^ 3 :=
  Nat.gcd_dvd_left _ _

theorem content_dvd_denominator (E : ShortModel) : E.content ∣ 27 * E.B.natAbs ^ 2 :=
  Nat.gcd_dvd_right _ _

private theorem ratio_numerator_natAbs (E : ShortModel) :
    (-4 * E.A ^ 3).natAbs = 4 * E.A.natAbs ^ 3 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  rfl

private theorem ratio_eq_mkRat (E : ShortModel) :
    E.ratio = mkRat (-4 * E.A ^ 3) (27 * E.B.natAbs ^ 2) := by
  have hden : ((27 * E.B.natAbs ^ 2 : ℕ) : ℤ) = 27 * E.B ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_pow_two]
    rfl
  rw [Rat.mkRat_eq_div, ← Int.cast_natCast, hden]
  push_cast [ratio]
  rfl

/-- The signed numerator of the ratio after dividing out the content. -/
theorem ratio_num (E : ShortModel) (hB : E.B ≠ 0) :
    E.ratio.num = (-4 * E.A ^ 3) / (E.content : ℤ) := by
  rw [E.ratio_eq_mkRat, Rat.num_mkRat, ite_eq_right (E.ratio_denominator_ne_zero hB),
    E.ratio_numerator_natAbs, Nat.gcd_comm]
  rfl

/-- The positive denominator of the ratio after dividing out the content. -/
theorem ratio_den (E : ShortModel) (hB : E.B ≠ 0) :
    E.ratio.den = 27 * E.B.natAbs ^ 2 / E.content := by
  rw [E.ratio_eq_mkRat, Rat.den_mkRat, ite_eq_right (E.ratio_denominator_ne_zero hB),
    E.ratio_numerator_natAbs, Nat.gcd_comm]
  rfl

theorem ratio_num_natAbs (E : ShortModel) (hB : E.B ≠ 0) :
    E.ratio.num.natAbs = 4 * E.A.natAbs ^ 3 / E.content := by
  have hdvd : (E.content : ℤ) ∣ -4 * E.A ^ 3 := by
    apply Int.dvd_natAbs.mp
    rw [E.ratio_numerator_natAbs]
    exact Int.natCast_dvd_natCast.mpr E.content_dvd_numerator
  rw [E.ratio_num hB, Int.natAbs_ediv_of_dvd hdvd, E.ratio_numerator_natAbs,
    Int.natAbs_natCast]

private theorem ratio_rat_denominator_ne_zero (E : ShortModel) (hB : E.B ≠ 0) :
    27 * (E.B : ℚ) ^ 2 ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hB))

theorem ratio_ne_zero (E : ShortModel) (hA : E.A ≠ 0) (hB : E.B ≠ 0) : E.ratio ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hA)))
    (E.ratio_rat_denominator_ne_zero hB)

theorem ratio_ne_one (E : ShortModel) (hE : E.IsNonsingular) (hB : E.B ≠ 0) : E.ratio ≠ 1 := by
  intro h
  have heq := (div_eq_iff (E.ratio_rat_denominator_ne_zero hB)).mp h
  rw [one_mul] at heq
  have hF : (E.F : ℚ) = 0 := by
    push_cast [F]
    rw [← heq]
    ring
  exact hE (Int.cast_eq_zero.mp hF)

theorem height_eq_content_mul_ratHeight (E : ShortModel) (hB : E.B ≠ 0) :
    E.height = E.content * ratHeight E.ratio := by
  rw [ratHeight, ← Nat.mul_max_mul_left, E.ratio_num_natAbs hB, E.ratio_den hB,
    Nat.mul_div_cancel' E.content_dvd_numerator, Nat.mul_div_cancel' E.content_dvd_denominator]
  rfl

theorem ratHeight_ratio (E : ShortModel) (hB : E.B ≠ 0) :
    ratHeight E.ratio = E.height / E.content := by
  rw [E.height_eq_content_mul_ratHeight hB, Nat.mul_div_cancel_left _ (E.content_pos hB)]

theorem log_ratHeight_ratio (E : ShortModel) (hB : E.B ≠ 0) :
    Real.log (ratHeight E.ratio : ℝ) = Real.log (E.height : ℝ) - Real.log (E.content : ℝ) := by
  have hg : (E.content : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (E.content_pos hB))
  have hu : (ratHeight E.ratio : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (ratHeight_pos E.ratio))
  rw [E.height_eq_content_mul_ratHeight hB, Nat.cast_mul, Real.log_mul hg hu, add_comm,
    add_sub_cancel_right]

end ShortModel

end Conductor
