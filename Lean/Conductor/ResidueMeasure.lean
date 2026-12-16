module

public import Conductor.Density
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical Function ENNReal

namespace Conductor.Local

open scoped Conductor.Local

variable (p : ℕ) [Fact p.Prime]

private def coordinateHaar : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

private instance : IsProbabilityMeasure (coordinateHaar p) where
  measure_univ := Measure.addHaarMeasure_self (K₀ := ⊤)

private instance : (coordinateHaar p).IsAddHaarMeasure := by
  unfold coordinateHaar
  infer_instance

private theorem haarProbability_prod :
    haarProbability p = (coordinateHaar p).prod (coordinateHaar p) :=
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

private theorem coordinate_residue_real (n : ℕ) (a : ZMod (p ^ n)) :
    (coordinateHaar p).real (PadicInt.toZModPow n ⁻¹' {a}) = 1 / (p : ℝ) ^ n := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r : ℤ_[p] →+* ZMod (p ^ n) := PadicInt.toZModPow n
  have hsurj : Function.Surjective r :=
    fun b => ⟨(b.val : ℤ_[p]), (map_natCast _ _).trans (ZMod.natCast_zmod_val _)⟩
  have he (b : ZMod (p ^ n)) :
      (coordinateHaar p).real (r ⁻¹' {b}) = (coordinateHaar p).real (r ⁻¹' {a}) := by
    obtain ⟨d, hd⟩ := hsurj (a - b)
    have hset : r ⁻¹' {b} = (fun x => d + x) ⁻¹' (r ⁻¹' {a}) := by
      ext x
      change r x = b ↔ r (d + x) = a
      rw [map_add, hd, sub_add_eq_add_sub, add_sub_assoc, add_eq_left, sub_eq_zero]
    rw [hset, Measure.real_def, measure_preimage_add]
    rfl
  have hm (b : ZMod (p ^ n)) : MeasurableSet (r ⁻¹' {b}) := by
    obtain ⟨x, rfl⟩ := hsurj b
    rw [show r ⁻¹' {r x} = {y | r x = r y} from Set.ext (fun _ => eq_comm)]
    exact (open_reduction_fiber p n x).measurableSet
  have hD : Pairwise (Disjoint on fun b : ZMod (p ^ n) => r ⁻¹' {b}) :=
    fun _ _ h => (Set.disjoint_singleton.mpr h).preimage _
  have hU : (⋃ b, r ⁻¹' {b}) = univ := by ext x; simp
  have h := measureReal_iUnion_fintype (μ := coordinateHaar p) hD hm
  rw [hU] at h
  simp_rw [he] at h
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ZMod.card, Nat.cast_pow] at h
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (eq_div_iff (pow_ne_zero _ hp)).mpr (by simpa [mul_comm, Measure.real_def, r] using h.symm)

private instance : NullSingletonClass (coordinateHaar p) where
  measure_singleton x := by
    apply (measureReal_eq_zero_iff (μ := coordinateHaar p) (s := {x})).mp
    apply le_antisymm _ measureReal_nonneg
    by_contra! hx
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (inv_lt_one_of_one_lt₀ hp)
    have he := measureReal_mono (μ := coordinateHaar p)
      (show {x} ⊆ PadicInt.toZModPow n ⁻¹' {PadicInt.toZModPow n x} from by simp)
    rw [coordinate_residue_real, one_div, ← inv_pow] at he
    exact (not_lt_of_ge he) hn

/-- The singular locus has zero Haar mass because each vertical section is finite. -/
theorem haarProbability_disc_zero :
    haarProbability p {x | disc p x = 0} = 0 := by
  have hc : Continuous (disc p) := by
    unfold disc
    fun_prop
  have hmeas : MeasurableSet {x | disc p x = 0} :=
    (isClosed_singleton.preimage hc : IsClosed (disc p ⁻¹' {0})).measurableSet
  rw [haarProbability_prod, Measure.prod_apply hmeas]
  suffices h : ∀ a : ℤ_[p], coordinateHaar p (Prod.mk a ⁻¹' {x | disc p x = 0}) = 0 by
    simp_rw [h, lintegral_zero]
  intro a
  let S : Set ℤ_[p] := Prod.mk a ⁻¹' {x | disc p x = 0}
  change coordinateHaar p S = 0
  by_cases hs : S.Nonempty
  · obtain ⟨b, hb⟩ := hs
    have hsub : S ⊆ {b, -b} := by
      intro y hy
      change disc p (a,y) = 0 at hy
      change disc p (a,b) = 0 at hb
      unfold disc at hy hb
      have h (y : ℤ_[p]) (hz : -16 * (4 * a ^ 3 + 27 * y ^ 2) = 0) :
          4 * a ^ 3 + 27 * y ^ 2 = 0 :=
        (mul_eq_zero.mp hz).resolve_left (by norm_num)
      have he : y ^ 2 = b ^ 2 :=
        mul_left_cancel₀ (by norm_num : (27 : ℤ_[p]) ≠ 0)
          (add_left_cancel ((h y hy).trans (h b hb).symm))
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he
    exact measure_mono_null hsub (((Set.finite_singleton (-b)).insert b).measure_zero _)
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

theorem haarProbability_nonprimitive :
    (haarProbability p).real {x | ¬ primitiveAt p x} = 1 / (p : ℝ) ^ 10 := by
  have hset : {x | ¬ primitiveAt p x} =
      (PadicInt.toZModPow 4 ⁻¹' {0}) ×ˢ (PadicInt.toZModPow 6 ⁻¹' {0}) := by
    have hker (m : ℕ) (x : ℤ_[p]) :
        PadicInt.toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    ext x
    simp [primitiveAt, hker]
  rw [hset, haarProbability_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, coordinate_residue_real, coordinate_residue_real,
      ← mul_div_mul_comm, one_mul, ← pow_add]

theorem haarProbability_primitive :
    (haarProbability p).real {x | primitiveAt p x} = 1 - 1 / (p : ℝ) ^ 10 := by
  have hmeas : MeasurableSet {x : Pair p | ¬ primitiveAt p x} := by
    have he (m : ℕ) : {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} =
        {x | PadicInt.toZModPow m 0 = PadicInt.toZModPow m x} := by
      ext x
      simp only [Set.mem_ofPred_eq, map_zero, eq_comm (a := (0 : ZMod (p ^ m))),
        ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have hh : {x : Pair p | ¬ primitiveAt p x} =
        {x : ℤ_[p] | (p : ℤ_[p]) ^ 4 ∣ x} ×ˢ {x : ℤ_[p] | (p : ℤ_[p]) ^ 6 ∣ x} := by
      ext x
      simp [primitiveAt]
    rw [hh, he 4, he 6]
    exact ((open_reduction_fiber p 4 0).prod (open_reduction_fiber p 6 0)).measurableSet
  have hset : {x : Pair p | primitiveAt p x} = {x | ¬ primitiveAt p x}ᶜ := by
    ext x
    simp
  rw [hset, measureReal_compl hmeas, probReal_univ, haarProbability_nonprimitive]

/-- Total mass of the disjoint local strata, with primitivity imposed. -/
theorem hasSum_haarProbability_stratum (h : ArithmeticInput p) (hs : StabilityInput p) :
    HasSum (fun k => (haarProbability p).real (stratum p h k)) (1 - 1 / (p : ℝ) ^ 10) := by
  have he := measure_iUnion (μ := haarProbability p) (pairwise_disjoint_stratum p h)
    (measurableSet_stratum p h hs)
  have hf : (∑' k, haarProbability p (stratum p h k)) ≠ ∞ := by
    rw [← he]
    exact measure_ne_top _ _
  have hh := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← he] at hh
  change HasSum (fun k => (haarProbability p).real (stratum p h k))
    ((haarProbability p).real (⋃ k, stratum p h k)) at hh
  rw [iUnion_stratum, measureReal_sdiff_null
    (show (haarProbability p).real {x | disc p x = 0} = 0 by
      rw [Measure.real_def, haarProbability_disc_zero, ENNReal.toReal_zero]),
    haarProbability_primitive] at hh
  exact hh

variable (n : ℕ)

private theorem fiber_measurable (a : ZMod (p ^ n) × ZMod (p ^ n)) :
    MeasurableSet (residue p n ⁻¹' {a}) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hm (b : ZMod (p ^ n)) : MeasurableSet (PadicInt.toZModPow n ⁻¹' {b} : Set ℤ_[p]) := by
    let x : ℤ_[p] := b.val
    have hx : PadicInt.toZModPow n x = b := (map_natCast _ _).trans (ZMod.natCast_zmod_val _)
    rw [← hx, show PadicInt.toZModPow n ⁻¹' {PadicInt.toZModPow n x} =
      {y | PadicInt.toZModPow n x = PadicInt.toZModPow n y} from Set.ext (fun _ => eq_comm)]
    exact (open_reduction_fiber p n x).measurableSet
  have hset : residue p n ⁻¹' {a} =
      (PadicInt.toZModPow n ⁻¹' {a.1}) ×ˢ (PadicInt.toZModPow n ⁻¹' {a.2}) := by
    ext x
    simp [residue, Prod.ext_iff]
  rw [hset]
  exact (hm a.1).prod (hm a.2)

private theorem fiber_real (a : ZMod (p ^ n) × ZMod (p ^ n)) :
    (haarProbability p).real (residue p n ⁻¹' {a}) = 1 / (p : ℝ) ^ (2 * n) := by
  have hset : residue p n ⁻¹' {a} =
      (PadicInt.toZModPow n ⁻¹' {a.1}) ×ˢ (PadicInt.toZModPow n ⁻¹' {a.2}) := by
    ext x
    simp [residue, Prod.ext_iff]
  rw [hset, haarProbability_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, coordinate_residue_real, coordinate_residue_real,
      ← mul_div_mul_comm, one_mul, ← pow_add, two_mul]

/-- Every congruence class in the two coefficient coordinates has equal Haar mass. -/
theorem haarProbability_residues (S : Finset (ZMod (p ^ n) × ZMod (p ^ n))) :
    (haarProbability p).real {x | residue p n x ∈ S} = (S.card : ℝ) / (p : ℝ) ^ (2 * n) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hUnion : {x | residue p n x ∈ S} = ⋃ b : S, residue p n ⁻¹' {b.val} := by
    ext x
    simp
  have hDisj : Pairwise (Disjoint on fun b : S => residue p n ⁻¹' {b.val}) :=
    fun _ _ h => (Set.disjoint_singleton.mpr (fun e => h (Subtype.ext e))).preimage _
  rw [hUnion, measureReal_iUnion_fintype hDisj (fun b => fiber_measurable p n b.val)]
  simp [fiber_real, div_eq_mul_inv]

private theorem coordinate_reduction_measurable (m : ℕ) :
    Measurable (PadicInt.toZModPow m : ℤ_[p] → ZMod (p^m)) := by
  apply measurable_to_countable
  intro x
  rw [show PadicInt.toZModPow m ⁻¹' {PadicInt.toZModPow m x} =
    {y | PadicInt.toZModPow m x = PadicInt.toZModPow m y} from Set.ext (fun _ => eq_comm)]
  exact (open_reduction_fiber p m x).measurableSet

private theorem coordinate_residues_real (m : ℕ) (S : Finset (ZMod (p^m))) :
    (coordinateHaar p).real {x | PadicInt.toZModPow m x ∈ S} = (S.card : ℝ) / (p : ℝ)^m := by
  have he : {x | PadicInt.toZModPow m x ∈ S} = ⋃ v : S, PadicInt.toZModPow m ⁻¹' {v.val} := by
    ext x
    simp
  have hd : Pairwise (Disjoint on fun v : S => PadicInt.toZModPow m ⁻¹' {v.val}) :=
    fun _ _ h => (Set.disjoint_singleton.mpr (fun e => h (Subtype.ext e))).preimage _
  rw [he, measureReal_iUnion_fintype hd (fun v =>
    (coordinate_reduction_measurable p m) (measurableSet_singleton v.val))]
  simp [coordinate_residue_real, div_eq_mul_inv]

/-- Haar averaging when the vertical residue set is specified at precision n
and the proportion of a row is periodic at precision m. -/
theorem haarProbability_row_average (m : ℕ) [NeZero (p^m)]
    (T : ZMod (p^n) → Finset (ZMod (p^n))) (w : ZMod (p^m) → ℝ)
    (hw : ∀ a : ℤ_[p], ((T (PadicInt.toZModPow n a)).card : ℝ) / (p : ℝ)^n =
      w (PadicInt.toZModPow m a)) :
    (haarProbability p).real {x | PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1)} =
      (∑ a : ZMod (p^m), w a) / (p : ℝ)^m := by
  let U : Set (Pair p) := {x | PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1)}
  let μ := coordinateHaar p
  let f := U.indicator (fun _ => (1 : ℝ))
  have hU : MeasurableSet U := by
    let S : Set (ZMod (p^n) × ZMod (p^n)) := {x | x.2 ∈ T x.1}
    have hres : Measurable (residue p n) :=
      ((coordinate_reduction_measurable p n).comp measurable_fst).prodMk
        ((coordinate_reduction_measurable p n).comp measurable_snd)
    exact hres (Set.to_countable S).measurableSet
  have hf : Integrable f (μ.prod μ) :=
    (integrableOn_const (measure_ne_top _ _)).integrable_indicator hU
  have hrow (a : ℤ_[p]) : (∫ b, f (a,b) ∂μ) = w (PadicInt.toZModPow m a) := by
    let V : Set ℤ_[p] := {b | PadicInt.toZModPow n b ∈ T (PadicInt.toZModPow n a)}
    have hm : MeasurableSet V := (coordinate_reduction_measurable p n)
      (Set.to_countable _).measurableSet
    change (∫ b, V.indicator (fun _ => (1 : ℝ)) b ∂μ) = _
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    exact (coordinate_residues_real p n _).trans (hw a)
  have hsum (a : ℤ_[p]) : w (PadicInt.toZModPow m a) =
      ∑ v : ZMod (p^m), (PadicInt.toZModPow m ⁻¹' {v}).indicator (fun _ => w v) a := by
    simp [indicator_apply]
  change (haarProbability p).real U = _
  rw [haarProbability_prod, ← show (∫ x, f x ∂μ.prod μ) = (μ.prod μ).real U by
    unfold f
    rw [integral_indicator_const _ hU, smul_eq_mul, mul_one]]
  rw [integral_prod f hf]
  simp_rw [hrow, hsum]
  rw [integral_finsetSum _ (fun v _ =>
    (integrableOn_const (measure_ne_top μ _)).integrable_indicator
      ((coordinate_reduction_measurable p m) (measurableSet_singleton v)))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_indicator_const _ ((coordinate_reduction_measurable p m) (measurableSet_singleton v)),
    smul_eq_mul, coordinate_residue_real, one_div, div_eq_mul_inv, mul_comm]

/-- The finite residue count used in the fixed-q limit gives the normalized Haar density. -/
theorem density_eq_residue_proportion (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) :
    ∃ (m : ℕ) (S : Finset (ZMod (p ^ m) × ZMod (p ^ m))),
      (∀ x, x ∈ stratum p h k ↔ residue p m x ∈ S) ∧
        (haarProbability p).real (stratum p h k) = (S.card : ℝ) / (p : ℝ) ^ (2 * m) := by
  obtain ⟨m, S, hS⟩ := stratum_residues p h hs k
  refine ⟨m, S, hS, ?_⟩
  rw [show stratum p h k = {x | residue p m x ∈ S} from Set.ext hS]
  exact haarProbability_residues p m S

end Conductor.Local

namespace Conductor

/-- The normalization used in the Euler product includes the local primitivity factor. -/
theorem hasSum_localDensity (h : ArithmeticInputs) (p : Nat.Primes)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) :
    HasSum (localDensity h p) (1 - 1 / (p.val : ℝ) ^ 10) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact Local.hasSum_haarProbability_stratum p.val (h p.val) (hs p.val)

end Conductor
