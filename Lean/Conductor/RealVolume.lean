module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Positivity and finiteness of the real volume in v2, formula (10).
The vertical slices of the cusp have integrable length O(|a|^(-3/2)). -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Conductor

def realRegion : Set (ℝ × ℝ) :=
  {z | 0 < |4 * z.1 ^ 3 + 27 * z.2 ^ 2| ∧ |4 * z.1 ^ 3 + 27 * z.2 ^ 2| < 1}

def realVolume : ℝ := volume.real realRegion

private def realSlice (a : ℝ) : Set ℝ := Prod.mk a ⁻¹' realRegion

theorem isOpen_realRegion : IsOpen realRegion := by
  have hf : Continuous (fun x : ℝ × ℝ => |4 * x.1 ^ 3 + 27 * x.2 ^ 2|) := by fun_prop
  exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

private theorem slice_cusp (a : ℝ) (ha : a < -1) :
    volume (realSlice a) ≤ ENNReal.ofReal ((-a) ^ (-(3 / 2 : ℝ))) := by
  let t := -a
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  let l := Real.sqrt ((4 * t ^ 3 - 1) / 27)
  let u := Real.sqrt ((4 * t ^ 3 + 1) / 27)
  let r := t ^ (3 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hr2 : r ^ 2 = t ^ 3 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast ht0.le, show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hl : l ^ 2 = (4 * t ^ 3 - 1) / 27 := Real.sq_sqrt (by linarith)
  have hu : u ^ 2 = (4 * t ^ 3 + 1) / 27 := Real.sq_sqrt (by linarith)
  have hlu : l ≤ u := (pow_le_pow_iff_left₀ hl0 hu0 (by decide : 2 ≠ 0)).mp (by
    rw [hl, hu]
    linarith)
  have hlr : r / 3 ≤ l :=
    (pow_le_pow_iff_left₀ (by positivity) hl0 (by decide : 2 ≠ 0)).mp (by
      rw [div_pow, hr2, hl]
      norm_num
      linarith)
  have hw : (u - l) * (u + l) = 2 / 27 := by
    calc
      _ = u ^ 2 - l ^ 2 := by ring
      _ = _ := by rw [hu, hl]; ring
  have hwidth : 2 * (u - l) ≤ r⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hr).mpr
    have hb := mul_le_mul_of_nonneg_left (show r ≤ 3 * (u + l) by linarith) (sub_nonneg.mpr hlu)
    calc
      2 * (u - l) * r ≤ 6 * ((u - l) * (u + l)) := by nlinarith
      _ ≤ 1 := by rw [hw]; norm_num
  have hsub : realSlice a ⊆ Icc l u ∪ Icc (-u) (-l) := by
    intro b hb
    have hf : |4 * a ^ 3 + 27 * b ^ 2| < 1 := hb.2
    have hp : l ^ 2 ≤ b ^ 2 ∧ b ^ 2 ≤ u ^ 2 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hf
      rw [hl, hu]
      dsimp [t]
      constructor <;> nlinarith
    have hAbs : l ≤ |b| ∧ |b| ≤ u := by
      rw [← pow_le_pow_iff_left₀ hl0 (abs_nonneg b) (by decide : 2 ≠ 0),
        ← pow_le_pow_iff_left₀ (abs_nonneg b) hu0 (by decide : 2 ≠ 0), sq_abs]
      exact hp
    by_cases hb0 : 0 ≤ b
    · exact Or.inl (abs_of_nonneg hb0 ▸ hAbs)
    · have hh := abs_of_neg (lt_of_not_ge hb0) ▸ hAbs
      exact Or.inr ⟨by linarith [hh.2], by linarith [hh.1]⟩
  calc
    volume (realSlice a) ≤ volume (Icc l u ∪ Icc (-u) (-l)) := measure_mono hsub
    _ ≤ volume (Icc l u) + volume (Icc (-u) (-l)) := measure_union_le _ _
    _ = ENNReal.ofReal (2 * (u - l)) := by
      rw [Real.volume_Icc, Real.volume_Icc, show -l - -u = u-l by ring,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hlu) (sub_nonneg.mpr hlu), two_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change 2 * (u - l) ≤ t ^ (-(3 / 2 : ℝ))
      rw [Real.rpow_neg ht0.le]
      exact hwidth

private theorem slice_bounded (a : ℝ) (ha : -1 ≤ a) :
    volume (realSlice a) ≤ ENNReal.ofReal 2 := by
  refine (measure_mono (show realSlice a ⊆ Icc (-1 : ℝ) 1 from ?_)).trans ?_
  · intro b hb
    have hf : |4 * a ^ 3 + 27 * b ^ 2| < 1 := hb.2
    have ha3 : (-1 : ℝ) ^ 3 ≤ a ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr ha
    have hsq : b ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hf).2]
    have hAbs : |b| ≤ 1 := (pow_le_pow_iff_left₀ (abs_nonneg b) zero_le_one (by decide : 2 ≠ 0)).mp
      (by simpa only [sq_abs, one_pow] using hsq)
    exact abs_le.mp hAbs
  · rw [Real.volume_Icc]
    norm_num

private theorem slice_empty (a : ℝ) (ha : 1 < a) : realSlice a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hf : |4 * a ^ 3 + 27 * b ^ 2| < 1 := hb.2
  have ha3 : (1 : ℝ) ^ 3 ≤ a ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr ha.le
  nlinarith [(abs_lt.mp hf).2, sq_nonneg b]

set_option maxHeartbeats 800000 in
theorem realRegion_volume_lt_top : (volume : Measure (ℝ × ℝ)) realRegion < ∞ := by
  let mid : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ => 2)
  let tail : ℝ → ℝ := (Iio (-1 : ℝ)).indicator (fun a => (-a) ^ (-(3 / 2 : ℝ)))
  have hm : Integrable mid := (integrableOn_const (C := (2 : ℝ))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have ht₀ : IntegrableOn (fun a : ℝ => a ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have ht₁ : IntegrableOn (fun a : ℝ => (-a) ^ (-(3 / 2 : ℝ))) (Iio (-1)) := by
    have hh : IntegrableOn (fun a : ℝ => a ^ (-(3 / 2 : ℝ))) (Ioi (-(-1 : ℝ))) := by
      simpa only [neg_neg] using ht₀
    exact hh.comp_neg_Iio
  have ht : Integrable tail := ht₁.integrable_indicator measurableSet_Iio
  rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_apply isOpen_realRegion.measurableSet]
  refine (lintegral_mono (g := fun a => ‖mid a + tail a‖ₑ) fun a => ?_).trans_lt
    (hm.add ht).hasFiniteIntegral
  change volume (realSlice a) ≤ ‖mid a + tail a‖ₑ
  by_cases ha : a < -1
  · have ham : a ∉ Icc (-1 : ℝ) 1 := fun h => (not_lt_of_ge h.1) ha
    unfold mid tail
    rw [indicator_of_notMem ham, indicator_of_mem (show a ∈ Iio (-1) from ha),
      zero_add, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact slice_cusp a ha
  · by_cases hab : 1 < a
    · simp [slice_empty a hab]
    · have ham : a ∈ Icc (-1 : ℝ) 1 := ⟨le_of_not_gt ha, le_of_not_gt hab⟩
      unfold mid tail
      rw [indicator_of_mem ham, indicator_of_notMem ha, add_zero, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact slice_bounded a ham.1

theorem realVolume_pos : 0 < realVolume := by
  have h : realRegion.Nonempty := ⟨(1 / 2, 0), by norm_num [realRegion]⟩
  exact ENNReal.toReal_pos (isOpen_realRegion.measure_pos volume h).ne' realRegion_volume_lt_top.ne

/-- The part of the unit discriminant region to the left of -R. -/
theorem volume_realRegion_left_tail {R : ℝ} (hR : 1 ≤ R) :
    (volume : Measure (ℝ × ℝ)) (realRegion ∩ Prod.fst ⁻¹' Iio (-R)) ≤
      ENNReal.ofReal (2 * R ^ (-1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := (Ioi R).indicator (fun a => a ^ (-(3 / 2 : ℝ)))
  have hRpos := zero_lt_one.trans_le hR
  have hg : Integrable g :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hRpos).integrable_indicator measurableSet_Ioi
  have hneg : Integrable (fun a => g (-a)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hm : MeasurableSet (realRegion ∩ Prod.fst ⁻¹' Iio (-R)) :=
    isOpen_realRegion.measurableSet.inter (measurable_fst measurableSet_Iio)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  refine (lintegral_mono (g := fun a => ENNReal.ofReal (g (-a))) fun a => ?_).trans_eq ?_
  · by_cases ha : a < -R
    · have ha' : a < -1 := ha.trans_le (neg_le_neg hR)
      have his : -a ∈ Ioi R := by simpa using (neg_lt_neg ha)
      have hset : (Prod.mk a) ⁻¹' (realRegion ∩ Prod.fst ⁻¹' Iio (-R)) = realSlice a := by
        ext b
        simp [realSlice, ha]
      rw [hset]
      change volume (realSlice a) ≤ ENNReal.ofReal ((Ioi R).indicator
        (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-a))
      rw [indicator_of_mem his]
      exact slice_cusp a ha'
    · have hset : (Prod.mk a) ⁻¹' (realRegion ∩ Prod.fst ⁻¹' Iio (-R)) = ∅ := by
        ext b
        simp [ha]
      rw [hset, measure_empty]
      positivity
  · have hnn (a : ℝ) : 0 ≤ g (-a) := by
      unfold g
      exact indicator_nonneg (fun _ hv => Real.rpow_nonneg (hRpos.le.trans (le_of_lt hv)) _) _
    rw [← ofReal_integral_eq_lintegral_ofReal hneg (Filter.Eventually.of_forall hnn)]
    congr 1
    rw [integral_neg_eq_self]
    unfold g
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) hRpos]
    norm_num
    ring

/-- The open real discriminant region at cutoff Y, with the same normalization
as the lattice-point problem in v2, §4.2. -/
def realDiscriminantRegion (Y : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < |4 * x.1 ^ 3 + 27 * x.2 ^ 2| ∧ |4 * x.1 ^ 3 + 27 * x.2 ^ 2| < Y}

theorem volume_realDiscriminantRegion {Y : ℝ} (hY : 0 < Y) :
    (volume : Measure (ℝ × ℝ)) (realDiscriminantRegion Y) =
      ENNReal.ofReal (Y ^ (5 / 6 : ℝ)) * volume realRegion := by
  let a := Y ^ ((3 : ℝ)⁻¹)
  let b := Y ^ ((2 : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hY _
  have hb : 0 < b := Real.rpow_pos_of_pos hY _
  have ha3 : a ^ 3 = Y := Real.rpow_inv_natCast_pow hY.le (by decide : 3 ≠ 0)
  have hb2 : b ^ 2 = Y := Real.rpow_inv_natCast_pow hY.le (by decide : 2 ≠ 0)
  let f : ℝ → ℝ := (a⁻¹ * ·)
  let g : ℝ → ℝ := (b⁻¹ * ·)
  have hpre : realDiscriminantRegion Y = Prod.map f g ⁻¹' realRegion := by
    ext z
    have he : 4 * (f z.1) ^ 3 + 27 * (g z.2) ^ 2 =
        (4 * z.1 ^ 3 + 27 * z.2 ^ 2) * Y⁻¹ := by
      dsimp [f, g]
      rw [mul_pow, mul_pow, inv_pow, inv_pow, ha3, hb2]
      ring
    change (0 < |4 * z.1 ^ 3 + 27 * z.2 ^ 2| ∧ |4 * z.1 ^ 3 + 27 * z.2 ^ 2| < Y) ↔
      0 < |4 * (f z.1) ^ 3 + 27 * (g z.2) ^ 2| ∧ |4 * (f z.1) ^ 3 + 27 * (g z.2) ^ 2| < 1
    rw [he, abs_mul, abs_of_pos (inv_pos.mpr hY), ← div_eq_mul_inv, div_pos_iff_of_pos_right hY,
      div_lt_iff₀ hY, one_mul]
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  rw [hpre, ← Measure.map_apply (hf.prodMap hg) isOpen_realRegion.measurableSet,
    MeasureTheory.Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hf hg]
  unfold f g
  rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'), Real.map_volume_mul_left (inv_ne_zero hb.ne'),
    inv_inv, inv_inv, abs_of_pos ha, abs_of_pos hb, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul ha.le,
    show a * b = Y ^ (5 / 6 : ℝ) by
      unfold a b
      rw [← Real.rpow_add hY]
      norm_num, Measure.smul_apply]
  rfl

theorem realVolume_discriminantRegion {Y : ℝ} (hY : 0 < Y) :
    (volume : Measure (ℝ × ℝ)).real (realDiscriminantRegion Y) =
      realVolume * Y ^ (5 / 6 : ℝ) := by
  rw [realVolume, Measure.real_def, Measure.real_def, volume_realDiscriminantRegion hY,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hY.le _), mul_comm]

end Conductor
