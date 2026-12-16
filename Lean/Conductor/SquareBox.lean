module

public import Conductor.SquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open Set Filter Asymptotics

namespace Conductor

theorem shortHeight_terms (E : ShortModel) {Z : ℝ} (h : (E.height : ℝ) ≤ Z) :
    4 * |(E.A:ℝ)|^3 ≤ Z ∧ 27 * (E.B:ℝ)^2 ≤ Z := by
  have ha (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simpa only [ShortModel.height,Nat.cast_max,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ha,sq_abs,
    max_le_iff] using h

theorem shortHeight_F (E : ShortModel) {Z : ℝ} (h : (E.height : ℝ) ≤ Z) :
    (E.F.natAbs : ℝ) ≤ 2*Z := by
  obtain ⟨ha,hb⟩ := shortHeight_terms E h
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,ShortModel.F]
  push_cast
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow,sq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 27),two_mul]
  exact add_le_add ha hb

theorem shortHeight_bounds (E : ShortModel) {T : ℝ} (hT : 1 ≤ T) (h : (E.height : ℝ) ≤ T^9) :
    |(E.A:ℝ)| ≤ T^3 ∧ |(E.B:ℝ)| ≤ T^(9/2:ℝ) := by
  obtain ⟨ha,hb⟩ := shortHeight_terms E h
  have hp := zero_le_one.trans hT
  constructor
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,show (3:ℕ)*3 = 9 by decide]
    linarith [abs_nonneg ((E.A:ℝ)^3), pow_nonneg (abs_nonneg (E.A:ℝ)) 3]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [sq_abs,← Real.rpow_mul_natCast hp,show (9/2:ℝ)*(2:ℕ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (one_mul ((E.B:ℝ)^2)).symm.le.trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 27) (sq_nonneg (E.B:ℝ))).trans hb)

def integerInterval (R : ℝ) : Finset ℤ := Finset.Icc (-(⌊R⌋₊:ℤ)) ⌊R⌋₊

theorem mem_integerInterval {a : ℤ} {R : ℝ} :
    a ∈ integerInterval R ↔ |(a:ℝ)| ≤ (⌊R⌋₊ : ℝ) := by
  rw [integerInterval,Finset.mem_Icc,abs_le]
  norm_cast

theorem mem_integerInterval_of_abs_le {a : ℤ} {R : ℝ} (ha : |(a:ℝ)| ≤ R) :
    a ∈ integerInterval R := by
  have he : |(a:ℝ)| = (a.natAbs:ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he] at ha
  rw [mem_integerInterval,he]
  exact_mod_cast Nat.le_floor ha

theorem card_integerInterval_le {R : ℝ} (hR : 0 ≤ R) :
    ((integerInterval R).card : ℝ) ≤ 2*R+1 := by
  rw [integerInterval,Int.card_Icc]
  have he : (↑⌊R⌋₊ + 1 - -↑⌊R⌋₊ : ℤ) = ((2*⌊R⌋₊+1:ℕ):ℤ) := by push_cast; ring
  rw [he,Int.toNat_natCast]
  push_cast
  linarith [Nat.floor_le hR]

theorem squareParam_power {X : ℝ} (hX : 0 ≤ X) :
    (X^(1/8:ℝ))^9 = X^(9/8:ℝ) := by
  rw [← Real.rpow_mul_natCast hX]
  congr 1
  norm_num

end Conductor
