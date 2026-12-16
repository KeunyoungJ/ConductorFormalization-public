module

public import Conductor.BoxDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Conductor

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem measurableSet_realBox (Z Y : ℝ) : MeasurableSet (realBox Z Y) := by
  have hF : Continuous (fun z : ℝ × ℝ => |4*z.1^3 + 27*z.2^2|) := by fun_prop
  have hH : Continuous (fun z : ℝ × ℝ => max (4 * |z.1|^3) (27*z.2^2)) := by fun_prop
  exact ((isOpen_lt continuous_const hF).measurableSet.inter
    (isOpen_lt hF continuous_const).measurableSet).inter
    (isClosed_le hH continuous_const).measurableSet

theorem volume_realBox_scale (Z : ℝ) {Y : ℝ} (hY : 0 < Y) :
    (volume : Measure (ℝ × ℝ)) (realBox Z Y) =
      ENNReal.ofReal (Y ^ (5/6 : ℝ)) * volume (realBox (Z/Y) 1) := by
  let a := Y ^ ((3:ℝ)⁻¹)
  let b := Y ^ ((2:ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hY _
  have hb : 0 < b := Real.rpow_pos_of_pos hY _
  have ha3 : a^3 = Y := Real.rpow_inv_natCast_pow hY.le (by decide : 3 ≠ 0)
  have hb2 : b^2 = Y := Real.rpow_inv_natCast_pow hY.le (by decide : 2 ≠ 0)
  let f : ℝ → ℝ := (a⁻¹ * ·)
  let g : ℝ → ℝ := (b⁻¹ * ·)
  have hf3 (x : ℝ) : (f x)^3 = x^3 / Y := by
    dsimp [f]
    rw [mul_pow,inv_pow,ha3,div_eq_mul_inv,mul_comm]
  have hg2 (x : ℝ) : (g x)^2 = x^2 / Y := by
    dsimp [g]
    rw [mul_pow,inv_pow,hb2,div_eq_mul_inv,mul_comm]
  have hfa (x : ℝ) : |f x|^3 = |x|^3 / Y := by
    unfold f
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha),mul_pow,inv_pow,ha3,div_eq_mul_inv,mul_comm]
  have hpre : realBox Z Y = Prod.map f g ⁻¹' realBox (Z/Y) 1 := by
    ext z
    change ( (0 < |4*z.1^3 + 27*z.2^2| ∧ |4*z.1^3 + 27*z.2^2| < Y) ∧
        max (4 * |z.1|^3) (27*z.2^2) ≤ Z) ↔
      ((0 < |4*(f z.1)^3 + 27*(g z.2)^2| ∧ |4*(f z.1)^3 + 27*(g z.2)^2| < 1) ∧
        max (4*|f z.1|^3) (27*(g z.2)^2) ≤ Z/Y)
    rw [hf3,hg2,hfa,← mul_div_assoc,← mul_div_assoc,← add_div,
      abs_div,abs_of_pos hY,div_pos_iff_of_pos_right hY,div_lt_iff₀ hY,one_mul,
      max_le_iff,max_le_iff]
    simp only [← mul_div_assoc,div_le_div_iff_of_pos_right hY]
  have hfm : Measurable f := by unfold f; fun_prop
  have hgm : Measurable g := by unfold g; fun_prop
  rw [hpre, ← Measure.map_apply (hfm.prodMap hgm) (measurableSet_realBox ..),
    Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hfm hgm]
  unfold f g
  rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'), Real.map_volume_mul_left (inv_ne_zero hb.ne'),
    inv_inv, inv_inv, abs_of_pos ha, abs_of_pos hb, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul ha.le,
    show a * b = Y ^ (5 / 6 : ℝ) by
      unfold a b
      rw [← Real.rpow_add hY]
      norm_num, Measure.smul_apply]
  rfl

theorem realVolume_realBox_scale (Z : ℝ) {Y : ℝ} (hY : 0 < Y) :
    volume.real (realBox Z Y) = mainScale Y * volume.real (realBox (Z/Y) 1) := by
  simp only [Measure.real_def,volume_realBox_scale Z hY,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hY.le _), mainScale]

private theorem realBox_unit_volume_error {Z : ℝ} (hZ : 16 ≤ Z) :
    realVolume - volume.real (realBox Z 1) ≤ 2 * (Z / 8) ^ (-1 / 6 : ℝ) := by
  let R := (Z / 8) ^ (1 / 3 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by norm_num)
  have hR3 : R ^ 3 = Z / 8 := by
    unfold R
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Z / 8),
      show (1 / 3 : ℝ) * ↑(3 : ℕ) = ↑(1 : ℕ) by norm_num, Real.rpow_natCast, pow_one]
  have hsup : realRegion \ realBox Z 1 ⊆ realRegion ∩ Prod.fst ⁻¹' Iio (-R) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change z.1 < -R
    by_contra! ha
    have hF : |4 * z.1 ^ 3 + 27 * z.2 ^ 2| < 1 := hz.1.2
    have hpos : z.1 ≤ 1 := by
      by_contra! h
      have hcube : (1 : ℝ)^3 ≤ z.1 ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr h.le
      nlinarith [(abs_lt.mp hF).2, sq_nonneg z.2]
    have haR : |z.1| ≤ R := abs_le.mpr ⟨ha, hpos.trans hR⟩
    have hacube : 4 * |z.1| ^ 3 ≤ Z / 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg z.1) haR 3
      rw [hR3] at hp
      linarith
    have habs : -(z.1 ^ 3) ≤ |z.1| ^ 3 := by rw [← abs_pow]; exact neg_le_abs _
    exact hz.2 ⟨hz.1, max_le_iff.mpr ⟨by linarith, by nlinarith [(abs_lt.mp hF).2]⟩⟩
  have hmeasure := (measure_mono hsup (μ := (volume : Measure (ℝ × ℝ)))).trans
    (volume_realRegion_left_tail hR)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  rw [← Measure.real_def, ENNReal.toReal_ofReal (by positivity),
    measureReal_sdiff (s₁ := realRegion) (s₂ := realBox Z 1) (fun _ hx => hx.1)
      (measurableSet_realBox Z 1) realRegion_volume_lt_top.ne] at hreal
  unfold realVolume
  refine hreal.trans_eq ?_
  unfold R
  rw [← Real.rpow_mul (by linarith : 0 ≤ Z / 8),
    show (1 / 3 : ℝ) * (-1 / 2) = -1 / 6 by norm_num]

/-- Uniform cusp volume omitted by the height cut when Y ≤ Z/16. -/
theorem realBox_volume_error {Z Y : ℝ} (hY : 0 < Y) (hZ : 16 * Y ≤ Z) :
    0 ≤ realVolume * mainScale Y - volume.real (realBox Z Y) ∧
    realVolume * mainScale Y - volume.real (realBox Z Y) ≤
      (2 * (8 : ℝ) ^ (1 / 6 : ℝ)) * Y * Z ^ (-1 / 6 : ℝ) := by
  have hZ₀ : 0 < Z := (by positivity : 0 < 16 * Y).trans_le hZ
  refine ⟨sub_nonneg.mpr (realBox_volume_le _ hY), ?_⟩
  have hbase := realBox_unit_volume_error ((le_div_iff₀ hY).mpr hZ)
  rw [realVolume_realBox_scale _ hY, mul_comm realVolume, ← mul_sub]
  calc
    _ ≤ mainScale Y * (2 * (Z / Y / 8) ^ (-1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hY.le _)
    _ = _ := by
      unfold mainScale
      rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow hZ₀.le hY.le,
        show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.rpow_neg hY.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
      simp only [div_eq_mul_inv, inv_inv]
      have hpow : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by
        rw [← Real.rpow_add hY, show (5 / 6 + 1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
      simp only [div_eq_mul_inv] at hpow
      linear_combination (2 * 8 ^ (1 * (6 : ℝ)⁻¹) * Z ^ (-(1 * (6 : ℝ)⁻¹))) * hpow

theorem tendsto_realVolume_realBox : Tendsto (fun Z : ℝ => volume.real (realBox Z 1))
    atTop (𝓝 realVolume) := by
  have hmono : Monotone (fun Z : ℝ => realBox Z 1) :=
    fun _ _ h _ hz => ⟨hz.1,hz.2.trans h⟩
  have hu : (⋃ Z : ℝ, realBox Z 1) = realRegion := by
    ext z
    refine ⟨fun hz => ((mem_iUnion.mp hz).choose_spec).1,fun hz => ?_⟩
    exact mem_iUnion.mpr ⟨_,hz,le_rfl⟩
  have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (ℝ × ℝ))) hmono
  rw [hu] at ht
  exact (ENNReal.continuousAt_toReal realRegion_volume_lt_top.ne).tendsto.comp ht

theorem tendsto_boxArea_normalized {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => volume.real (realBox (X^(9/8:ℝ)) (c*X)) / mainScale X)
      atTop (𝓝 (realVolume * mainScale c)) := by
  have ht : Tendsto (fun X : ℝ => X^(9/8:ℝ)/(c*X)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).const_mul_atTop
      (inv_pos.mpr hc)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show (1/8:ℝ) = 9/8 - 1 by norm_num,Real.rpow_sub hX,Real.rpow_one]
    field_simp
  rw [mul_comm realVolume]
  refine ((tendsto_realVolume_realBox.comp ht).const_mul (mainScale c)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  have hm : mainScale X ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [realVolume_realBox_scale _ (mul_pos hc hx),
    show mainScale (c*X) = mainScale c * mainScale X from Real.mul_rpow hc.le hx.le]
  dsimp only [Function.comp_apply]
  field_simp

/-- Fixed congruence conditions in the growing height box have their
normalized Lebesgue and residue mass. -/
theorem tendsto_residueBox_normalized {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (S : Finset (ZMod M × ZMod M)) :
    Tendsto (fun X : ℝ => ((residueBox (X^(9/8:ℝ)) (c*X) S).ncard : ℝ) / mainScale X)
      atTop (𝓝 ((S.card : ℝ)/(M:ℝ)^2 * (realVolume * mainScale c))) := by
  let a : ℝ := (S.card : ℝ)/(M:ℝ)^2
  let b (X : ℝ) := volume.real (realBox (X^(9/8:ℝ)) (c*X))
  let f (X : ℝ) := ((residueBox (X^(9/8:ℝ)) (c*X) S).ncard : ℝ)
  have ht : Tendsto (fun X : ℝ => (f X - a*b X)/mainScale X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    let err (X : ℝ) := a*48*((M:ℝ)^2 * X^(-(5/6):ℝ) + M * X^(-(13/48):ℝ))
    have he : Tendsto err atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        ((((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/6)).const_mul ((M:ℝ)^2)).add
            ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 13/48)).const_mul (M:ℝ))).const_mul (a*48))
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    have hp := zero_lt_one.trans_le hX
    have hMain : 0 < mainScale X := Real.rpow_pos_of_pos hp _
    have hbox := latticeDiscrepancy_48 (X^(9/8:ℝ)) (c*X)
      (Real.one_le_rpow hX (by norm_num)) (mul_pos hc hp) M hM S
    change |f X - a * b X| ≤ a * (48*((M:ℝ)^2 + M*(X^(9/8:ℝ))^(1/2:ℝ))) at hbox
    change |(f X - a*b X)/mainScale X| ≤ err X
    rw [abs_div,abs_of_pos hMain]
    refine (div_le_div_of_nonneg_right hbox hMain.le).trans_eq ?_
    unfold err mainScale
    rw [← Real.rpow_mul hp.le, show (9/8:ℝ)*(1/2) = 9/16 by norm_num,
      mul_div_assoc, mul_div_assoc, add_div, mul_div_assoc,
      ← Real.rpow_sub hp, show (9/16:ℝ) - 5/6 = -(13/48) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_neg hp.le, div_eq_mul_inv ((M:ℝ)^2)]
    ring
  have ha := (tendsto_boxArea_normalized hc).const_mul a
  have hsum := ht.add ha
  rw [zero_add] at hsum
  exact hsum.congr' (Eventually.of_forall fun X => by rw [sub_div,mul_div_assoc,sub_add_cancel])

end Conductor
