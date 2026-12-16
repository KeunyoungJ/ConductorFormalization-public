module

public import Conductor.Weierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

namespace Conductor.ShortModel

variable (p : ℕ) [Fact p.Prime]

/-- The short Weierstrass equation over the p-adic field. -/
def padicCurve (E : ShortModel) : WeierstrassCurve ℚ_[p] := ⟨0, 0, 0, E.A, E.B⟩

instance (E : ShortModel) : (E.padicCurve p).IsShortNF := ⟨rfl, rfl, rfl⟩

instance (E : ShortModel) : (E.padicCurve p).IsIntegral ℤ_[p] :=
  isIntegral_of_exists_lift ℤ_[p] ⟨0, by simp [padicCurve]⟩ ⟨0, by simp [padicCurve]⟩
    ⟨0, by simp [padicCurve]⟩
    ⟨(E.A : ℤ_[p]), by simp [padicCurve]⟩
    ⟨(E.B : ℤ_[p]), by simp [padicCurve]⟩

theorem padicCurve_Δ (E : ShortModel) : (E.padicCurve p).Δ = (E.equationDiscriminant : ℚ_[p]) := by
  rw [Δ_of_isShortNF]
  simp [padicCurve, equationDiscriminant, F]

theorem padicCurve_valuation_Δ (E : ShortModel) :
    (E.padicCurve p).Δ.valuation = padicValInt p E.equationDiscriminant := by
  rw [padicCurve_Δ, Padic.valuation_intCast]

private theorem norm_le_one_of_int (z : ℤ_[p]) :
    ‖algebraMap ℤ_[p] ℚ_[p] z‖ ≤ 1 := by
  rw [PadicInt.algebraMap_apply, PadicInt.norm_coe]
  exact PadicInt.norm_le_one z

private theorem valuation_le_one_iff_norm (x : ℚ_[p]) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := exists_lift_of_le_one hx
    exact norm_le_one_of_int p z
  · intro hx
    let z : ℤ_[p] := ⟨x, hx⟩
    change ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] z) ≤ 1
    exact valuation_le_one _ z

theorem valuation_le_iff_padic_valuation_ge {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) x ≤ ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) y ↔
      y.valuation ≤ x.valuation := by
  let v := (maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have hv := (zero_lt_iff.mpr (v.ne_zero_iff.mpr hy) : 0 < v y)
  have h := valuation_le_one_iff_norm p (x / y)
  rw [Valuation.map_div, div_le_one₀ hv, Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
    Padic.valuation_mul hx (inv_ne_zero hy), Padic.valuation_inv, ← sub_eq_add_neg, sub_nonneg] at h
  exact h

private theorem valuation_lt_one_iff_norm (x : ℚ_[p]) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) x < 1 ↔ ‖x‖ < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hvx := ((maximalIdeal ℤ_[p]).valuation ℚ_[p]).ne_zero_iff.mpr hx
  have h := valuation_le_one_iff_norm p x⁻¹
  rw [map_inv₀, norm_inv, inv_le_one₀ (zero_lt_iff.mpr hvx),
    inv_le_one₀ (norm_pos_iff.mpr hx)] at h
  exact not_iff_not.mp (by simpa only [not_lt] using h)

private theorem valuation_eq_one_iff_norm (x : ℚ_[p]) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) x = 1 ↔ ‖x‖ = 1 := by
  simp only [le_antisymm_iff, valuation_le_one_iff_norm p]
  have h := not_congr (valuation_lt_one_iff_norm p x)
  simpa only [not_lt] using and_congr_right (a := ‖x‖ ≤ 1) (fun _ => h)

private theorem scale_valuation_le (C : VariableChange ℚ_[p]) (n : ℕ) (c z : ℤ)
    (hc : c ≠ 0) (hz : z ≠ 0) (h : ‖(↑C.u⁻¹ : ℚ_[p]) ^ n * ((c : ℚ_[p]) * z)‖ ≤ 1) :
    (n : ℤ) * (↑C.u : ℚ_[p]).valuation ≤ (padicValInt p c : ℤ) + padicValInt p z := by
  have hc' : (c : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hz' : (z : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (pow_ne_zero _ C.u⁻¹.ne_zero)
    (mul_ne_zero hc' hz'), Padic.valuation_pow, Padic.valuation_mul hc' hz',
    Units.val_inv_eq_inv_val, Padic.valuation_inv, Padic.valuation_intCast,
    Padic.valuation_intCast, mul_neg, neg_add_eq_sub] at h
  exact sub_nonneg.mp h

/-- A change that lowers the discriminant cannot lower it by more than allowed by the
valuations of the constants in c₄ and c₆, unless the short coefficients were nonprimitive. -/
theorem valuation_scale_lt (E : ShortModel) (hE : E.IsPrimitive) (C : VariableChange ℚ_[p])
    (hC : (C • E.padicCurve p).IsIntegral ℤ_[p]) (m : ℕ)
    (h₄ : 4 + padicValInt p (-48) ≤ 4 * m)
    (h₆ : 6 + padicValInt p (-864) ≤ 6 * m) :
    (↑C.u : ℚ_[p]).valuation < m := by
  by_contra! hm
  let := hC
  have hnorm₄ := norm_le_one_of_int p (integralModel ℤ_[p] (C • E.padicCurve p)).c₄
  have hnorm₆ := norm_le_one_of_int p (integralModel ℤ_[p] (C • E.padicCurve p)).c₆
  rw [integralModel_c₄_eq, variableChange_c₄, c₄_of_isShortNF] at hnorm₄
  rw [integralModel_c₆_eq, variableChange_c₆, c₆_of_isShortNF] at hnorm₆
  apply hE p (Fact.out : p.Prime)
  constructor
  · rw [padicValInt_dvd_iff]
    by_cases hA : E.A = 0
    · exact Or.inl hA
    right
    have hu := scale_valuation_le p C 4 (-48) E.A (by decide) hA hnorm₄
    omega
  · rw [padicValInt_dvd_iff]
    by_cases hB : E.B = 0
    · exact Or.inl hB
    right
    have hu := scale_valuation_le p C 6 (-864) E.B (by decide) hB hnorm₆
    omega

omit [Fact p.Prime] in
private theorem prime_not_dvd_two_three (hp5 : 5 ≤ p) :
    (¬p ∣ 2) ∧ (¬p ∣ 3) :=
  ⟨fun h => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h),
    fun h => (show ¬p ≤ 3 by omega) (Nat.le_of_dvd (by decide) h)⟩

private theorem prime_not_dvd_c₄_c₆_constants (hp5 : 5 ≤ p) :
    (¬(p : ℤ) ∣ -48) ∧ (¬(p : ℤ) ∣ -864) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h2, h3⟩ := prime_not_dvd_two_three p hp5
  constructor
  · rw [dvd_neg, show (48 : ℤ) = (48 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (48 : ℕ) = 2 ^ 4 * 3 by decide, hp.dvd_mul]
    exact fun h => h.elim (fun d => h2 (hp.dvd_of_dvd_pow d)) h3
  · rw [dvd_neg, show (864 : ℤ) = (864 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (864 : ℕ) = 2 ^ 5 * 3 ^ 3 by decide, hp.dvd_mul]
    exact fun h => h.elim (fun d => h2 (hp.dvd_of_dvd_pow d)) (fun d => h3 (hp.dvd_of_dvd_pow d))

/-- A primitive integer short equation is minimal at every prime at least five. -/
theorem padicCurve_isMinimal_of_five_le (E : ShortModel) (hE : E.IsPrimitive) (hp5 : 5 ≤ p) :
    (E.padicCurve p).IsMinimal ℤ_[p] := by
  obtain ⟨h4, h6⟩ := prime_not_dvd_c₄_c₆_constants p hp5
  refine ⟨⟨by simpa only [one_smul] using (inferInstance : (E.padicCurve p).IsIntegral ℤ_[p]), ?_⟩⟩
  intro C hC _
  have hval := valuation_scale_lt p E hE C hC 1
    (by simp [padicValInt.eq_zero_of_not_dvd h4]) (by simp [padicValInt.eq_zero_of_not_dvd h6])
  let := hC
  change (valuation_Δ_aux ℤ_[p] (C • E.padicCurve p)).val ≤
    (valuation_Δ_aux ℤ_[p] (1 • E.padicCurve p)).val
  simp only [one_smul, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow]
  have hInv : ‖(↑C.u⁻¹ : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, Units.val_inv_eq_inv_val, Padic.valuation_inv]
    omega
  have hv := (valuation_le_one_iff_norm p _).mpr hInv
  exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hv)

private theorem int_norm_eq_one_of_not_dvd (z : ℤ) (h : ¬(p : ℤ) ∣ z) :
    ‖(z : ℚ_[p])‖ = 1 := by
  apply le_antisymm
  · simpa [PadicInt.algebraMap_apply] using norm_le_one_of_int p (z : ℤ_[p])
  · exact le_of_not_gt (fun hz => h (Padic.norm_intCast_lt_one_iff.mp hz))

private theorem valuation_Δ_lt_one_iff (E : ShortModel) (hp5 : 5 ≤ p) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) (E.padicCurve p).Δ < 1 ↔ (p : ℤ) ∣ E.F := by
  have hp : p.Prime := Fact.out
  have h2 := (prime_not_dvd_two_three p hp5).1
  have hd : ¬(p : ℤ) ∣ -16 := by
    rw [dvd_neg, show (16 : ℤ) = (16 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (16 : ℕ) = 2 ^ 4 by decide]
    exact fun h => h2 (hp.dvd_of_dvd_pow h)
  rw [valuation_lt_one_iff_norm p, padicCurve_Δ, equationDiscriminant, Int.cast_mul,
    norm_mul, int_norm_eq_one_of_not_dvd p (-16) hd, one_mul,
    Padic.norm_intCast_lt_one_iff]

private theorem valuation_c₄_lt_one_iff (E : ShortModel) (hp5 : 5 ≤ p) :
    ((maximalIdeal ℤ_[p]).valuation ℚ_[p]) (E.padicCurve p).c₄ < 1 ↔ (p : ℤ) ∣ E.A := by
  have hd := (prime_not_dvd_c₄_c₆_constants p hp5).1
  rw [valuation_lt_one_iff_norm p, c₄_of_isShortNF]
  change ‖((-48 : ℤ) : ℚ_[p]) * (E.A : ℚ_[p])‖ < 1 ↔ _
  rw [norm_mul, int_norm_eq_one_of_not_dvd p (-48) hd, one_mul, Padic.norm_intCast_lt_one_iff]

/-- At a prime at least five, divisibility of F and A forces divisibility of B. -/
theorem dvd_B_of_dvd_F_of_dvd_A (E : ShortModel) (hp5 : 5 ≤ p)
    (hF : (p : ℤ) ∣ E.F) (hA : (p : ℤ) ∣ E.A) : (p : ℤ) ∣ E.B := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h3n := (prime_not_dvd_two_three p hp5).2
  have h3 : ¬(p : ℤ) ∣ 27 := by
    rw [show (27 : ℤ) = (27 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (27 : ℕ) = 3 ^ 3 by decide]
    exact fun h => h3n ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have hmon : (p : ℤ) ∣ 4 * E.A ^ 3 :=
    dvd_mul_of_dvd_right (hA.trans (dvd_pow_self _ (by decide))) _
  have hB := dvd_sub hF hmon
  have heq : E.F - 4 * E.A ^ 3 = 27 * E.B ^ 2 := by
    unfold F
    ring
  rw [heq, hp.dvd_mul] at hB
  exact hp.dvd_of_dvd_pow (hB.resolve_left h3)

theorem padicCurve_hasGoodReduction_iff (E : ShortModel) (hE : E.IsPrimitive) (hp5 : 5 ≤ p) :
    (E.padicCurve p).HasGoodReduction ℤ_[p] ↔ ¬(p : ℤ) ∣ E.F := by
  have hm := padicCurve_isMinimal_of_five_le p E hE hp5
  rw [hasGoodReduction_iff, and_iff_right hm,
    valuation_eq_one_iff_norm p]
  have hle : ‖(E.padicCurve p).Δ‖ ≤ 1 := by
    rw [← integralModel_Δ_eq ℤ_[p] (E.padicCurve p)]
    exact norm_le_one_of_int p _
  rw [hle.ge_iff_eq.symm, ← not_lt, ← valuation_lt_one_iff_norm p, valuation_Δ_lt_one_iff p E hp5]

theorem padicCurve_hasMultiplicativeReduction_iff (E : ShortModel) (hE : E.IsPrimitive)
    (hp5 : 5 ≤ p) : (E.padicCurve p).HasMultiplicativeReduction ℤ_[p] ↔
      (p : ℤ) ∣ E.F ∧ ¬(p : ℤ) ∣ E.A := by
  have hm := padicCurve_isMinimal_of_five_le p E hE hp5
  rw [hasMultiplicativeReduction_iff, and_iff_right hm,
    valuation_Δ_lt_one_iff p E hp5, valuation_eq_one_iff_norm p]
  have hle : ‖(E.padicCurve p).c₄‖ ≤ 1 := by
    rw [← integralModel_c₄_eq ℤ_[p] (E.padicCurve p)]
    exact norm_le_one_of_int p _
  rw [hle.ge_iff_eq.symm, ← not_lt, ← valuation_lt_one_iff_norm p, valuation_c₄_lt_one_iff p E hp5]

theorem padicCurve_hasAdditiveReduction_iff (E : ShortModel) (hE : E.IsPrimitive) (hp5 : 5 ≤ p) :
    (E.padicCurve p).HasAdditiveReduction ℤ_[p] ↔ (p : ℤ) ∣ E.A ∧ (p : ℤ) ∣ E.B := by
  have hm := padicCurve_isMinimal_of_five_le p E hE hp5
  rw [hasAdditiveReduction_iff, and_iff_right hm, valuation_Δ_lt_one_iff p E hp5,
    valuation_c₄_lt_one_iff p E hp5]
  exact ⟨fun ⟨hF, hA⟩ => ⟨hA, dvd_B_of_dvd_F_of_dvd_A p E hp5 hF hA⟩,
    fun ⟨hA, hB⟩ => ⟨dvd_add
      (dvd_mul_of_dvd_right (hA.trans (dvd_pow_self _ (by decide))) _)
      (dvd_mul_of_dvd_right (hB.trans (dvd_pow_self _ (by decide))) _), hA⟩⟩

private theorem c₄_c₆_constant_bounds (hp23 : p = 2 ∨ p = 3) :
    padicValInt p (-48) ≤ 4 ∧ padicValInt p (-864) ≤ 5 := by
  have h₄ : ¬ (p : ℤ) ^ 5 ∣ -48 := by
    rcases hp23 with rfl | rfl <;> decide
  have h₆ : ¬ (p : ℤ) ^ 6 ∣ -864 := by
    rcases hp23 with rfl | rfl <;> decide
  rw [padicValInt_dvd_iff] at h₄ h₆
  omega

/-- At 2 and 3 an integral change can lower the discriminant valuation by at most 12. -/
theorem valuation_scale_le_one_of_two_or_three (E : ShortModel) (hE : E.IsPrimitive)
    (hp23 : p = 2 ∨ p = 3) (C : VariableChange ℚ_[p])
    (hC : (C • E.padicCurve p).IsIntegral ℤ_[p]) : (↑C.u : ℚ_[p]).valuation ≤ 1 := by
  obtain ⟨h4, h6⟩ := c₄_c₆_constant_bounds p hp23
  have h := valuation_scale_lt p E hE C hC 2 (by omega) (by omega)
  omega

/-- Difference between the two discriminant valuations under a rational local change. -/
theorem valuation_Δ_variableChange (E : ShortModel) (hE : E.IsNonsingular)
    (C : VariableChange ℚ_[p]) :
    (E.padicCurve p).Δ.valuation - (C • E.padicCurve p).Δ.valuation =
      12 * (↑C.u : ℚ_[p]).valuation := by
  have hΔ : (E.padicCurve p).Δ ≠ 0 := by
    rw [padicCurve_Δ, Int.cast_ne_zero, equationDiscriminant]
    exact mul_ne_zero (by decide) hE
  rw [variableChange_Δ, Padic.valuation_mul (pow_ne_zero _ C.u⁻¹.ne_zero) hΔ,
    Padic.valuation_pow, Units.val_inv_eq_inv_val, Padic.valuation_inv]
  omega

/-- The short equation and a minimal equation have equal discriminant valuations at tame primes,
and their difference is either zero or twelve at 2 and 3. -/
theorem valuation_Δ_sub_minimal (E : ShortModel) (hE : E.IsPrimitive)
    (hn : E.IsNonsingular) (C : VariableChange ℚ_[p]) (hC : (C • E.padicCurve p).IsMinimal ℤ_[p]) :
    if 5 ≤ p then (E.padicCurve p).Δ.valuation = (C • E.padicCurve p).Δ.valuation
    else (E.padicCurve p).Δ.valuation - (C • E.padicCurve p).Δ.valuation = 0 ∨
      (E.padicCurve p).Δ.valuation - (C • E.padicCurve p).Δ.valuation = 12 := by
  let W := E.padicCurve p
  have hΔ : W.Δ ≠ 0 := by
    change (E.padicCurve p).Δ ≠ 0
    rw [padicCurve_Δ, Int.cast_ne_zero, equationDiscriminant]
    exact mul_ne_zero (by decide) hn
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hΔ
  let := hC
  have hlift : (C⁻¹ • (C • W)).IsIntegral ℤ_[p] := by
    rw [inv_smul_smul]
    infer_instance
  have h := hC.val_Δ_maximal.le hlift
  simp only [inv_smul_smul, one_smul] at h
  change (valuation_Δ_aux ℤ_[p] W).val ≤ (valuation_Δ_aux ℤ_[p] (C • W)).val at h
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h
  have hmin := (valuation_le_iff_padic_valuation_ge p hΔ hΔ').mp h
  have hdiff := valuation_Δ_variableChange p E hn C
  by_cases hp5 : 5 ≤ p
  · rw [ite_eq_left hp5]
    have hrev := (padicCurve_isMinimal_of_five_le p E hE hp5).val_Δ_maximal.le
      (inferInstance : (C • W).IsIntegral ℤ_[p])
    simp only [one_smul] at hrev
    change (valuation_Δ_aux ℤ_[p] (C • W)).val ≤ (valuation_Δ_aux ℤ_[p] W).val at hrev
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hrev
    exact le_antisymm ((valuation_le_iff_padic_valuation_ge p hΔ' hΔ).mp hrev) hmin
  · rw [ite_eq_right hp5]
    have hp23 : p = 2 ∨ p = 3 := by
      have hp : p.Prime := Fact.out
      have hp' := hp.two_le
      have h4 : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
      omega
    have hscale := valuation_scale_le_one_of_two_or_three p E hE hp23 C
      (inferInstance : (C • W).IsIntegral ℤ_[p])
    change W.Δ.valuation - (C • W).Δ.valuation = 0 ∨
      W.Δ.valuation - (C • W).Δ.valuation = 12
    change W.Δ.valuation - (C • W).Δ.valuation = _ at hdiff
    omega

end Conductor.ShortModel
