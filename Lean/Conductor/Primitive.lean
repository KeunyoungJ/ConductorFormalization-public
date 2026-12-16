module

public import Conductor.ShortModel
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor.ShortModel

/-- Dividing out common fourth and sixth powers gives a primitive integer model. -/
theorem exists_primitive_scale (E : ShortModel) (hE : E.IsNonsingular) :
    ∃ P : ShortModel, P.IsPrimitive ∧ P.IsNonsingular ∧
      ∃ s : ℕ, 0 < s ∧ E = P.scale (s : ℤ) := by
  classical
  generalize hn : E.F.natAbs = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hprimitive : E.IsPrimitive
    · exact ⟨E, hprimitive, hE, 1, Nat.one_pos, by simp [scale]⟩
    unfold IsPrimitive at hprimitive
    simp only [not_forall, not_not] at hprimitive
    obtain ⟨p, hp, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hprimitive
    let Q : ShortModel := ⟨a, b⟩
    have hscale : E = Q.scale (p : ℤ) := by
      cases E
      exact congrArg₂ ShortModel.mk ha hb
    have hF : E.F = (p : ℤ) ^ 12 * Q.F := by rw [hscale, F_scale]
    have hQ : Q.IsNonsingular := by
      intro hzero
      exact hE (by simp [hF, hzero])
    have hlt : Q.F.natAbs < n := by
      rw [← hn, hF, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hp12 : 1 < p ^ 12 := Nat.one_lt_pow (by decide) hp.one_lt
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp12 (Int.natAbs_pos.mpr hQ)
    obtain ⟨P, hP, hPn, s, hs, hQs⟩ := ih _ hlt Q hQ rfl
    refine ⟨P, hP, hPn, s * p, Nat.mul_pos hs hp.pos, ?_⟩
    rw [hscale, hQs, Nat.cast_mul]
    simp [scale, mul_pow, mul_left_comm, mul_comm]

private theorem den_pow_dvd_of_rat_scale {r : ℚ} {a b : ℤ} {k : ℕ}
    (h : (b : ℚ) = r ^ k * (a : ℚ)) : (r.den : ℤ) ^ k ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hr : r ^ k = Rat.divInt b a := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff haQ).2 h.symm
  rw [← Nat.cast_pow, ← Rat.den_pow, hr]
  exact Rat.den_dvd b a

private theorem den_eq_one_of_primitive {E E' : ShortModel} (hE : E.IsPrimitive) {r : ℚ}
    (hA : (E'.A : ℚ) = r ^ 4 * (E.A : ℚ))
    (hB : (E'.B : ℚ) = r ^ 6 * (E.B : ℚ)) : r.den = 1 := by
  by_contra hden
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hden
  have hpz : (p : ℤ) ∣ (r.den : ℤ) := Int.natCast_dvd_natCast.mpr hpdvd
  exact hE p hp ⟨(pow_dvd_pow_of_dvd hpz 4).trans (den_pow_dvd_of_rat_scale hA),
    (pow_dvd_pow_of_dvd hpz 6).trans (den_pow_dvd_of_rat_scale hB)⟩

private theorem eq_inv_pow_mul {r a b : ℚ} {k : ℕ} (hr : r ≠ 0)
    (h : b = r ^ k * a) : a = (r⁻¹) ^ k * b := by
  rw [h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, one_mul]

/-- Two primitive integer models in the same rational scaling orbit coincide. -/
theorem eq_of_isPrimitive_of_rat_scale {E E' : ShortModel}
    (hE : E.IsPrimitive) (hE' : E'.IsPrimitive) {r : ℚ} (hr : r ≠ 0)
    (hA : (E'.A : ℚ) = r ^ 4 * (E.A : ℚ))
    (hB : (E'.B : ℚ) = r ^ 6 * (E.B : ℚ)) : E = E' := by
  have hden := den_eq_one_of_primitive hE hA hB
  have hinv := den_eq_one_of_primitive hE' (eq_inv_pow_mul hr hA) (eq_inv_pow_mul hr hB)
  rw [Rat.den_inv_of_ne_zero hr] at hinv
  have hnum : r = (r.num : ℚ) := ((Rat.den_eq_one_iff r).mp hden).symm
  have hsign : r = 1 ∨ r = -1 := by
    rw [hnum]
    exact_mod_cast Int.natAbs_eq_iff.mp hinv
  have hpowers : r ^ 4 = 1 ∧ r ^ 6 = 1 := by
    rcases hsign with rfl | rfl <;> decide
  have ha : E.A = E'.A := Rat.intCast_inj.mp (by simpa only [hpowers.1, one_mul] using hA.symm)
  have hb : E.B = E'.B := Rat.intCast_inj.mp (by simpa only [hpowers.2, one_mul] using hB.symm)
  cases E
  cases E'
  exact congrArg₂ ShortModel.mk ha hb

private theorem exists_int_mul_of_den_dvd {q : ℚ} {d : ℕ} (hd : q.den ∣ d) (k : ℕ) :
    ∃ c : ℤ, (c : ℚ) = (d : ℚ) ^ (k + 1) * q := by
  obtain ⟨e, he⟩ := hd
  have hdq : (d : ℚ) * q = (e : ℚ) * (q.num : ℚ) := by
    rw [he, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  refine ⟨(d : ℤ) ^ k * ((e : ℤ) * q.num), ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    pow_succ, mul_assoc, hdq]

/-- Clearing denominators gives a nonsingular integer model on the rational scaling orbit. -/
theorem exists_integral_rat_scale (a b : ℚ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ E : ShortModel, E.IsNonsingular ∧ ∃ d : ℕ, 0 < d ∧
      (E.A : ℚ) = (d : ℚ) ^ 4 * a ∧ (E.B : ℚ) = (d : ℚ) ^ 6 * b := by
  let d : ℕ := a.den * b.den
  have hd : 0 < d := Nat.mul_pos a.den_pos b.den_pos
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨A, hA⟩ := exists_int_mul_of_den_dvd (q := a) (d := d) (dvd_mul_right _ _) 3
  obtain ⟨B, hB⟩ := exists_int_mul_of_den_dvd (q := b) (d := d) (dvd_mul_left _ _) 5
  let E : ShortModel := ⟨A, B⟩
  have hF : (E.F : ℚ) = (d : ℚ) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
    change ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) = _
    push_cast
    rw [hA, hB]
    ring
  have hE : E.IsNonsingular := by
    intro hzero
    rw [hzero, Int.cast_zero] at hF
    exact mul_ne_zero (pow_ne_zero _ hdQ) h hF.symm
  exact ⟨E, hE, d, hd, hA, hB⟩

/-- A nonsingular rational coefficient pair has one primitive integer representative
under scaling by a nonzero rational number. -/
theorem existsUnique_primitive_rat_scale (a b : ℚ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃! P : ShortModel, P.IsPrimitive ∧ P.IsNonsingular ∧ ∃ r : ℚ, r ≠ 0 ∧
      (P.A : ℚ) = r ^ 4 * a ∧ (P.B : ℚ) = r ^ 6 * b := by
  obtain ⟨E, hE, d, hd, hA, hB⟩ := exists_integral_rat_scale a b h
  obtain ⟨P, hP, hPn, s, hs, hscale⟩ := exists_primitive_scale E hE
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have hEA : (E.A : ℚ) = (s : ℚ) ^ 4 * (P.A : ℚ) := by
    rw [hscale]
    simp [scale]
  have hEB : (E.B : ℚ) = (s : ℚ) ^ 6 * (P.B : ℚ) := by
    rw [hscale]
    simp [scale]
  let r : ℚ := (s : ℚ)⁻¹ * (d : ℚ)
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hsQ) hdQ
  have hPA : (P.A : ℚ) = r ^ 4 * a := by
    rw [eq_inv_pow_mul hsQ hEA, hA, ← mul_assoc, ← mul_pow]
  have hPB : (P.B : ℚ) = r ^ 6 * b := by
    rw [eq_inv_pow_mul hsQ hEB, hB, ← mul_assoc, ← mul_pow]
  refine ⟨P, ⟨hP, hPn, r, hr, hPA, hPB⟩, ?_⟩
  rintro Q ⟨hQ, _, t, ht, hQA, hQB⟩
  apply eq_of_isPrimitive_of_rat_scale hQ hP (r := r * t⁻¹) (mul_ne_zero hr (inv_ne_zero ht))
  · rw [hPA, eq_inv_pow_mul ht hQA, ← mul_assoc, ← mul_pow]
  · rw [hPB, eq_inv_pow_mul ht hQB, ← mul_assoc, ← mul_pow]

end Conductor.ShortModel
