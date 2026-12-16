module

public import Conductor.CoverDensity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open scoped Classical
open MeasureTheory

namespace Conductor

/-- Weighted mass of the kth local stratum in the Euler product. -/
def weightedDensity (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) : ℝ :=
  (p.val : ℝ) ^ (5 * (k : ℝ) / 6) * localDensity h p k

theorem localDensity_nonneg (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    0 ≤ localDensity h p k := by
  unfold localDensity
  exact measureReal_nonneg

theorem weightedDensity_nonneg (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    0 ≤ weightedDensity h p k :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (localDensity_nonneg h p k)

theorem density_le_weightedDensity (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    localDensity h p k ≤ weightedDensity h p k := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have hpow : (1 : ℝ) ≤ (p.val : ℝ) ^ (5 * (k : ℝ) / 6) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp (by positivity : (0 : ℝ) ≤ 5 * (k : ℝ) / 6)
  conv_lhs => rw [← one_mul (localDensity h p k)]
  exact mul_le_mul_of_nonneg_right hpow (localDensity_nonneg h p k)

theorem weightedDensity_le_cover (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (p : Nat.Primes) (k : ℕ) :
    weightedDensity h p k ≤ weightedCover h (5/6) (p.val^k) := by
  unfold weightedDensity weightedCover
  rw [coverMass_prime_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show 5 * (k : ℝ) / 6 = (k : ℝ) * (5/6) by ring]
  exact mul_le_mul_of_nonneg_left (localDensity_le_primeCoverMass h p hs k)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem summable_weightedDensity (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (p : Nat.Primes) :
    Summable (weightedDensity h p) :=
  Summable.of_nonneg_of_le (weightedDensity_nonneg h p) (weightedDensity_le_cover h hs p)
    (summable_weighted_prime h _ (by norm_num) p)

private theorem density_deficit_le (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (p : Nat.Primes) :
    0 ≤ 1 - localDensity h p 0 ∧
      1 - localDensity h p 0 ≤ 1 / (p.val : ℝ)^10 + coverTail h (5/6) p := by
  have hu := hasSum_localDensity h p hs
  have he := hu.summable.sum_add_tsum_nat_add 1
  rw [hu.tsum_eq, Finset.sum_range_one] at he
  have htail := (summable_nat_add_iff 1).mpr hu.summable
  have htail' := (summable_nat_add_iff 1).mpr (summable_weighted_prime h (5/6) (by norm_num) p)
  have hb := htail.tsum_le_tsum (fun k => (density_le_weightedDensity h p _).trans
    (weightedDensity_le_cover h hs p (k+1))) htail'
  have hnon : 0 ≤ ∑' k : ℕ, localDensity h p (k+1) :=
    tsum_nonneg (fun k => localDensity_nonneg h p (k+1))
  change (∑' k : ℕ, localDensity h p (k+1)) ≤ coverTail h (5/6) p at hb
  have hn : (0 : ℝ) ≤ 1 / (p.val : ℝ)^10 := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem summable_prime_inverse_tenth : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ)^10) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(10 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  have he := hs.comp_injective hi
  refine he.congr fun p => ?_
  change (p.val : ℝ) ^ (-(10 : ℝ)) = 1 / (p.val : ℝ)^10
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, one_div]

private theorem summable_localDensity_deficit (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) :
    Summable (fun p => 1 - localDensity h p 0) :=
  Summable.of_nonneg_of_le (fun p => (density_deficit_le h hs p).1)
    (fun p => (density_deficit_le h hs p).2)
    (summable_prime_inverse_tenth.add (summable_coverTail h (5/6) (by norm_num)))

theorem multipliable_localDensity_zero (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) :
    Multipliable (fun p => localDensity h p 0) :=
  (Real.multipliable_one_add_of_summable (summable_localDensity_deficit h hs).neg).congr (fun p => by simp)

theorem multipliable_localDensity_factorization (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (q : ℕ) :
    Multipliable (fun p => localDensity h p (q.factorization p.val)) := by
  have hg : Summable (fun p => 1 - localDensity h p (q.factorization p.val)) := by
    refine (summable_localDensity_deficit h hs).congr_cofinite ?_
    apply Filter.eventually_cofinite.mpr
    refine ((q.primeFactors.finite_toSet).preimage
      (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => p.val)).injOn).subset ?_
    intro p hp
    by_contra hp'
    have hz : q.factorization p.val = 0 := Finsupp.notMem_support_iff.mp hp'
    exact hp (congrArg (fun k => 1 - localDensity h ⟨p.val,p.property⟩ k) hz.symm)
  exact (Real.multipliable_one_add_of_summable hg.neg).congr (fun p => by simp)

private theorem weightedLocalFactor_pos (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (p : Nat.Primes) :
    0 < ∑' k, weightedDensity h p k := by
  have hh := hasSum_localDensity h p hs
  have he := hh.summable.tsum_le_tsum (density_le_weightedDensity h p)
    (summable_weightedDensity h hs p)
  rw [hh.tsum_eq] at he
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hpow : (1 : ℝ) < (p.val : ℝ)^10 := one_lt_pow₀ hp (by decide)
  exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hpow)).mpr hpow)) he

/-- All Euler factors are summable and their infinite product is positive. -/
theorem densityProduct_hasProd_pos (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) :
    HasProd (fun p => ∑' k, weightedDensity h p k) (densityProduct (localDensity h)) ∧
      0 < densityProduct (localDensity h) := by
  let F (p : Nat.Primes) := ∑' k, weightedDensity h p k
  have hFpos (p : Nat.Primes) : 0 < F p := weightedLocalFactor_pos h hs p
  have hbound (p : Nat.Primes) : ‖F p - 1‖ ≤ 1 / (p.val : ℝ)^10 + 2 * coverTail h (5/6) p := by
    have he := (summable_weightedDensity h hs p).sum_add_tsum_nat_add 1
    change _ = F p at he
    rw [Finset.sum_range_one, show weightedDensity h p 0 = localDensity h p 0 by simp [weightedDensity]] at he
    have htail := (summable_nat_add_iff 1).mpr (summable_weightedDensity h hs p)
    have hcover := (summable_nat_add_iff 1).mpr (summable_weighted_prime h (5/6) (by norm_num) p)
    have hle := htail.tsum_le_tsum (fun k => weightedDensity_le_cover h hs p (k+1)) hcover
    change (∑' k : ℕ, weightedDensity h p (k+1)) ≤ coverTail h (5/6) p at hle
    have hnn : 0 ≤ ∑' k : ℕ, weightedDensity h p (k+1) :=
      tsum_nonneg (fun k => weightedDensity_nonneg h p (k+1))
    obtain ⟨hd0,hd⟩ := density_deficit_le h hs p
    have hc := coverTail_nonneg h (5/6) p
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hg := summable_prime_inverse_tenth.add ((summable_coverTail h (5/6) (by norm_num)).mul_left 2)
  have hsum : Summable (fun p => F p - 1) := hg.of_norm_bounded hbound
  have hlog := Real.summable_log_one_add_of_summable hsum
  have hlog' : Summable (fun p => Real.log (F p)) := by simpa using hlog
  change HasProd F (∏' p, F p) ∧ 0 < ∏' p, F p
  exact ⟨(Real.multipliable_of_summable_log hFpos hlog').hasProd,
    (Real.rexp_tsum_eq_tprod hFpos hlog') ▸ Real.exp_pos _⟩

end Conductor
