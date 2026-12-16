module

public import Conductor.RationalSpacing
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Dyadic summation on the three-pointed line, v2 §2, Lemma 2.2. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

def quotient (τ : ℝ) (u : ℚ) : ℝ :=
  (ratRadical u : ℝ) / (ratHeight u : ℝ)^(1-2*τ)

def seriesWeight (s δ : ℝ) (u : ℚ) : ℝ :=
  if u ≠ 0 ∧ u ≠ 1 then (ratHeight u : ℝ)^(s-δ) / (ratRadical u : ℝ)^s else 0

theorem seriesWeight_nonneg (s δ : ℝ) (u : ℚ) : 0 ≤ seriesWeight s δ u := by
  unfold seriesWeight
  split <;> positivity

theorem mem_admissible_iff {τ Y : ℝ} {u : ℚ} :
    u ∈ admissible τ Y ↔ (u ≠ 0 ∧ u ≠ 1) ∧ quotient τ u ≤ Y := by
  have hU : (0 : ℝ) < ratHeight u := by exact_mod_cast ratHeight_pos u
  unfold quotient
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hU _), and_assoc]
  rfl

theorem seriesWeight_le {τ s δ : ℝ} (hd : 2*s*τ ≤ δ) (u : ℚ) :
    seriesWeight s δ u ≤ 1 / (quotient τ u)^s := by
  have hU : (1 : ℝ) ≤ ratHeight u := by exact_mod_cast ratHeight_pos u
  have hp := zero_lt_one.trans_le hU
  have hR : (0 : ℝ) < ratRadical u := by exact_mod_cast ratRadical_pos u
  unfold seriesWeight quotient
  rw [Real.div_rpow hR.le (by positivity), one_div_div, ← Real.rpow_mul hp.le]
  split
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      (by positivity)
  · positivity

private theorem shell_le {τ s δ a C : ℝ} (hs : 0 < s) (hd : 2*s*τ ≤ δ)
    (h : ∀ Y : ℝ, 1 ≤ Y → (admissible τ Y).Finite ∧
      ((admissible τ Y).ncard : ℝ) ≤ C * Y ^ a)
    (k : ℕ) (S : Finset ℚ) (hS : ∀ u ∈ S, (u ≠ 0 ∧ u ≠ 1) ∧
      (2:ℝ)^k ≤ quotient τ u ∧ quotient τ u ≤ (2:ℝ)^(k+1)) :
    ∑ u ∈ S, seriesWeight s δ u ≤ (C * 2^a) * ((2:ℝ)^(a-s))^k := by
  have hp : (0:ℝ) < (2:ℝ)^k := by positivity
  obtain ⟨hf,hc⟩ := h _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k+1))
  have hsub : (S : Set ℚ) ⊆ admissible τ ((2:ℝ)^(k+1)) :=
    fun u hu => mem_admissible_iff.mpr ⟨(hS u hu).1,(hS u hu).2.2⟩
  have hn := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hn
  calc
    _ ≤ ∑ _u ∈ S, 1 / ((2:ℝ)^k)^s := by
      apply Finset.sum_le_sum
      intro u hu
      exact (seriesWeight_le hd u).trans (one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow hp.le (hS u hu).2.1 hs.le))
    _ = S.card * (1 / ((2:ℝ)^k)^s) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C * ((2:ℝ)^(k+1))^a * (1 / ((2:ℝ)^k)^s) :=
      mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).mpr hn).trans hc) (by positivity)
    _ = _ := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), sub_mul,
        Real.rpow_sub (by norm_num : (0:ℝ) < 2), mul_comm a (k:ℝ), mul_comm s (k:ℝ)]
      ring

theorem series_of_spacing {τ s δ a C : ℝ} (hs : 0 < s) (ha : a < s)
    (hd : 2*s*τ ≤ δ) (hC : 0 ≤ C)
    (h : ∀ Y : ℝ, 1 ≤ Y → (admissible τ Y).Finite ∧
      ((admissible τ Y).ncard : ℝ) ≤ C * Y ^ a) :
    Summable (seriesWeight s δ) := by
  classical
  let small := (h 1 le_rfl).1.toFinset
  let b (k : ℕ) := (C * 2^a) * ((2:ℝ)^(a-s))^k
  have hb : Summable b :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
        (sub_neg.mpr ha))).mul_left _
  have hex (u : ℚ) : ∃ k : ℕ, quotient τ u ≤ (2:ℝ)^(k+1) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (quotient τ u) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩
  let idx (u : ℚ) := Nat.find (hex u)
  refine summable_of_sum_le (seriesWeight_nonneg s δ)
    (c := (∑ u ∈ small, seriesWeight s δ u) + ∑' k, b k) ?_
  intro S
  let T := S.filter fun u => u ≠ 0 ∧ u ≠ 1
  have hT : ∑ u ∈ T, seriesWeight s δ u = ∑ u ∈ S, seriesWeight s δ u := by
    apply Finset.sum_filter_of_ne
    intro u _ hu
    by_contra he
    exact hu (ite_eq_right he)
  rw [← hT, ← Finset.sum_filter_add_sum_filter_not T (fun u => quotient τ u ≤ 1)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => seriesWeight_nonneg s δ u)
    intro u hu
    obtain ⟨hu,hq⟩ := Finset.mem_filter.mp hu
    exact (h 1 le_rfl).1.mem_toFinset.mpr (mem_admissible_iff.mpr ⟨(Finset.mem_filter.mp hu).2,hq⟩)
  · let U := T.filter (fun u => ¬ quotient τ u ≤ 1)
    have him (u : ℚ) (hu : u ∈ U) : idx u ∈ U.image idx := Finset.mem_image_of_mem _ hu
    rw [← Finset.sum_fiberwise_of_maps_to him]
    refine le_trans ?_ (hb.sum_le_tsum (U.image idx) (fun k _ => by unfold b; positivity))
    apply Finset.sum_le_sum
    intro k _
    apply shell_le hs hd h k
    intro u hu
    obtain ⟨hu,hk⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hq⟩ := Finset.mem_filter.mp hu
    rw [← hk]
    refine ⟨(Finset.mem_filter.mp hu).2,?_,Nat.find_spec (hex u)⟩
    cases he : idx u with
    | zero => simpa using (lt_of_not_ge hq).le
    | succ m =>
      have hm : m < Nat.find (hex u) := show m < idx u by omega
      exact (lt_of_not_ge (Nat.find_min (hex u) hm)).le

theorem series_of_truncated {W : Type*} [TopologicalSpace W] {H : HeightData W}
    {n : ℕ} [NeZero n] (G : ChartComparison H n) (hn : 3 ≤ n) {τ s δ : ℝ}
    (hτ : 0 < τ) (ht : τ < 1/2) (hA : TruncatedInequality H τ)
    (ha : alpha n < s) (hd : 2*s*τ ≤ δ) : Summable (seriesWeight s δ) := by
  obtain ⟨C,hC,h⟩ := spacing_of_truncated G hn hτ ht hA
  exact series_of_spacing ((zero_lt_one.trans_le (one_le_alpha hn)).trans ha) ha hd hC h

end Conductor.Diagonal
