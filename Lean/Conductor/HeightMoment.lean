module

public import Conductor.TwistFiber
public import Conductor.RationalSeries
public import Conductor.Moment
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! From the rational series to the height moment (v2, Proposition 3.1).
The local conductor inputs, the geometric comparison and the truncated
height inequality are independent hypotheses. -/

@[expose] public noncomputable section

namespace Conductor.PrimitiveModel

open Diagonal

private theorem power_transfer {U H N K R d s δ : ℝ} (hu : 0 < U) (huh : U ≤ H)
    (hn : 0 < N) (hk : 0 < K) (hr : 0 < R) (hd : 0 < d)
    (hs : 1 < s) (hδ : δ = (s-1)/12) (hl : H^(1/6:ℝ) / N ≤ K*U/(R*d)) :
    H^(1/6:ℝ) / N^s * U^δ ≤ K^s * (U^(s-δ) / R^s * (1 / d^s)) := by
  have hp := hu.trans_le huh
  have hδ0 : 0 ≤ δ := by linarith
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu δ)
  calc
    _ = H^(1/6:ℝ) / N^s * U^(δ+δ) := by rw [Real.rpow_add hu, mul_assoc]
    _ ≤ H^(1/6:ℝ) / N^s * H^(δ+δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu.le huh (add_nonneg hδ0 hδ0)) (by positivity)
    _ = (H^(1/6:ℝ) / N)^s := by
      rw [Real.div_rpow (by positivity) hn.le, ← Real.rpow_mul hp.le, div_mul_eq_mul_div,
        ← Real.rpow_add hp, show 1/6 + (δ+δ) = (1/6)*s by linarith]
    _ ≤ (K*U/(R*d))^s := Real.rpow_le_rpow (by positivity) hl (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hk.le hu.le,
        Real.mul_rpow hr.le hd.le, Real.rpow_sub hu, div_eq_mul_inv (U^s)]
      have hU := (Real.rpow_pos_of_pos hu δ).ne'
      field_simp

def productWeight (s δ : ℝ) (z : ℚ × ℕ) : ℝ :=
  seriesWeight s δ z.1 * (1 / (z.2 : ℝ)^s)

theorem productWeight_nonneg (s δ : ℝ) (z : ℚ × ℕ) : 0 ≤ productWeight s δ z :=
  mul_nonneg (seriesWeight_nonneg ..) (by positivity)

theorem regularWeight_le_product (h : ArithmeticInputs) {s δ : ℝ} (hs : 1 < s)
    (hδ : δ = (s-1)/12) {E : PrimitiveModel} (he : Regular E) :
    regularWeight (conductor h ∘ classOf) s E * (ratHeight (twistKey E).1 : ℝ)^δ ≤
      ((6:ℝ)^14)^s * productWeight s δ (twistKey E) := by
  have hd := conductor_dvd h E
  have hn := conductor_pos (conductor h ∘ classOf) E hd
  have ht := E.val.height_rpow_div_le E.property.1 he.1 he.2 hn.ne'
    (fun _ hp h5 => prime_dvd_conductor h E hp h5) (sq_dvd_conductor h E)
  have hu : ratHeight E.val.ratio ≤ E.val.height := by
    rw [E.val.height_eq_content_mul_ratHeight he.2]
    exact Nat.le_mul_of_pos_left _ (E.val.content_pos he.2)
  have hreg := And.intro (E.val.ratio_ne_zero he.1 he.2) (E.val.ratio_ne_one E.property.2 he.2)
  unfold Regular at he
  have hw : seriesWeight s δ (twistKey E).1 =
      (ratHeight E.val.ratio : ℝ)^(s-δ) / (ratRadical E.val.ratio : ℝ)^s :=
    ite_eq_left hreg
  rw [regularWeight,ite_eq_left he,productWeight,hw]
  exact power_transfer (Nat.cast_pos.mpr (ratHeight_pos _)) (Nat.cast_le.mpr hu)
    (Nat.cast_pos.mpr hn) (by norm_num) (Nat.cast_pos.mpr (ratRadical_pos _))
    (Nat.cast_pos.mpr E.val.outsideTwistFactor_pos) hs hδ ht

theorem moment_of_series (h : ArithmeticInputs) {s : ℝ} (hs : 1 < s)
    (hseries : Summable (seriesWeight s ((s-1)/12))) :
    Summable (regularWeight (conductor h ∘ classOf) s) := by
  classical
  let δ := (s-1)/12
  let w := regularWeight (conductor h ∘ classOf) s
  have hw : 0 ≤ w := by
    intro E
    change 0 ≤ regularWeight _ _ E
    unfold regularWeight
    split <;> positivity
  have hh : Summable (productWeight s δ) :=
    hseries.mul_of_nonneg (Real.summable_one_div_nat_rpow.mpr hs)
      (seriesWeight_nonneg s _) (fun k => show 0 ≤ 1 / (k : ℝ)^s by positivity)
  obtain ⟨C,hC,hcard⟩ := twist_multiplicity (show 0 < δ by unfold δ; linarith)
  let K := ((6:ℝ)^14)^s
  have hk : 0 < K := by unfold K; positivity
  have hf (z : ℚ × ℕ) (S : Finset PrimitiveModel)
      (hS : ∀ E ∈ S, Regular E ∧ twistKey E = z) :
      ∑ E ∈ S, w E ≤ C * K * productWeight s δ z := by
    let U : ℝ := (ratHeight z.1 : ℝ)^δ
    have hu : 0 < U := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (ratHeight_pos _)) _
    apply le_of_mul_le_mul_right _ hu
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _E ∈ S, K * productWeight s δ z := by
        apply Finset.sum_le_sum
        intro E he
        have hle := regularWeight_le_product h hs (δ := δ) rfl (hS E he).1
        rw [(hS E he).2] at hle
        exact hle
      _ = (S.card : ℝ) * (K * productWeight s δ z) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ C * U * (K * productWeight s δ z) :=
        mul_le_mul_of_nonneg_right (hcard z S hS) (mul_nonneg hk.le (productWeight_nonneg ..))
      _ = _ := by ring
  refine summable_of_sum_le hw (c := ∑' z, C * K * productWeight s δ z) ?_
  intro S
  let T := S.filter Regular
  have heq : ∑ E ∈ T, w E = ∑ E ∈ S, w E := by
    apply Finset.sum_filter_of_ne
    intro E _ hE
    by_contra hreg
    exact hE (ite_eq_right hreg)
  have him (E : PrimitiveModel) (hE : E ∈ T) : twistKey E ∈ T.image twistKey :=
    Finset.mem_image_of_mem _ hE
  rw [← heq, ← Finset.sum_fiberwise_of_maps_to him]
  refine le_trans ?_ ((hh.mul_left (C*K)).sum_le_tsum (T.image twistKey)
    (fun z _ => mul_nonneg (mul_pos hC hk).le (productWeight_nonneg ..)))
  apply Finset.sum_le_sum
  intro z _
  apply hf
  intro E he
  obtain ⟨he,hz⟩ := Finset.mem_filter.mp he
  exact ⟨(Finset.mem_filter.mp he).2,hz⟩

theorem moment_of_truncated (h : ArithmeticInputs) {W : Type*} [TopologicalSpace W]
    {H : HeightData W} {n : ℕ} [NeZero n] (G : ChartComparison H n) (hn : 3 ≤ n)
    {τ s : ℝ} (hτ : 0 < τ) (ht : τ < 1/2) (hA : TruncatedInequality H τ)
    (ha : alpha n < s) (hd : 2*s*τ ≤ (s-1)/12) :
    Summable (regularWeight (conductor h ∘ classOf) s) :=
  moment_of_series h ((one_le_alpha hn).trans_lt ha)
    (series_of_truncated G hn hτ ht hA ha hd)

end Conductor.PrimitiveModel
