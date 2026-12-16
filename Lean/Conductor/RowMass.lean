module

public import Conductor.LocalRows
public import Conductor.DivisorBound
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical

namespace Conductor

/-- The product of Haar masses in eq:conditions. -/
def rowMass (h : ArithmeticInputs) (r d : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors.attach,
    letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    (Local.haarProbability p.val).real {x | Local.disc p.val x ≠ 0 ∧
      Local.rowCondition p.val (h p.val) (r.factorization p.val) (d.factorization p.val) x}

private def rowCoverFactor (h : ArithmeticInputs) (p k : ℕ) : ℝ :=
  if hp : p.Prime then
    if k = 0 then 1 else
      primeCoverMass h ⟨p,hp⟩ k + (if k ≤ 4 then (p : ℝ)^(-10 : ℤ) else 0)
  else 1

private theorem rowCoverFactor_nonneg (h : ArithmeticInputs) (p k : ℕ) :
    0 ≤ rowCoverFactor h p k := by
  unfold rowCoverFactor
  split <;> try positivity
  split <;> try positivity
  exact add_nonneg (primeCoverMass_nonneg ..) (by split <;> positivity)

private def rowCover (h : ArithmeticInputs) (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, rowCoverFactor h p (r.factorization p)

private theorem rowCover_nonneg (h : ArithmeticInputs) (r : ℕ) : 0 ≤ rowCover h r :=
  Finset.prod_nonneg (fun p _ => rowCoverFactor_nonneg h p _)

private theorem rowCover_mul (h : ArithmeticInputs) {r d : ℕ} (hc : r.Coprime d) :
    rowCover h (r*d) = rowCover h r * rowCover h d := by
  by_cases hr : r = 0
  · subst r
    have hd : d = 1 := by simpa using hc
    simp [rowCover, hd]
  by_cases hd : d = 0
  · subst d
    have hr' : r = 1 := by simpa using hc
    simp [rowCover, hr']
  unfold rowCover
  rw [Nat.primeFactors_mul hr hd, Finset.prod_union hc.disjoint_primeFactors,
    Nat.factorization_mul_of_coprime hc]
  simp only [Finsupp.coe_add, Pi.add_apply]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [show d.factorization p = 0 from Finsupp.notMem_support_iff.mp
      (fun hd => Finset.disjoint_left.mp hc.disjoint_primeFactors hp hd), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [show r.factorization p = 0 from Finsupp.notMem_support_iff.mp
      (fun hr => Finset.disjoint_left.mp hc.disjoint_primeFactors hr hp), zero_add]

theorem rowMass_nonneg (h : ArithmeticInputs) (r d : ℕ) : 0 ≤ rowMass h r d :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

private theorem rowMass_le_rowCover (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    {r d : ℕ} (hr : r ≠ 0) (hd : d ∣ r) (hsq : Squarefree (r/d)) :
    rowMass h r d ≤ rowCover h r := by
  have hd₀ : d ≠ 0 := fun hz => hr (Nat.zero_dvd.mp (hz ▸ hd))
  have hrdiv : r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd)
    (Nat.pos_of_ne_zero hd₀)).ne'
  unfold rowMass rowCover
  rw [← Finset.prod_attach r.primeFactors (fun p => rowCoverFactor h p (r.factorization p))]
  refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun p _ => ?_
  let q := p.val
  have hq : q.Prime := (Nat.mem_primeFactors.mp p.property).1
  let : Fact q.Prime := ⟨hq⟩
  have hk : 0 < r.factorization q := hq.factorization_pos_of_dvd hr (Nat.mem_primeFactors.mp p.property).2.1
  have heq : (r/d).factorization q + d.factorization q = r.factorization q := by
    have he := congrArg (fun n : ℕ => n.factorization q) (Nat.div_mul_cancel hd)
    change (r/d*d).factorization q = r.factorization q at he
    rwa [Nat.factorization_mul hrdiv hd₀] at he
  have hquot := (Nat.squarefree_iff_factorization_le_one hrdiv).mp hsq q
  change (Local.haarProbability q).real _ ≤ rowCoverFactor h q (r.factorization q)
  refine (Local.rowCondition_mass_le q h hs _ _).trans ?_
  rw [rowCoverFactor, dite_eq_left hq, ite_eq_right hk.ne']
  refine add_le_add (le_refl _) ?_
  change (if d.factorization q < 4 then (q : ℝ)^(-10 : ℤ) else 0) ≤
    (if r.factorization q ≤ 4 then (q : ℝ)^(-10 : ℤ) else 0)
  split_ifs with hi hk' hk'
  · exact le_rfl
  · omega
  · positivity
  · exact le_rfl

private theorem summable_weighted_rowCover (h : ArithmeticInputs) {s : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) : Summable (fun r : ℕ => (r : ℝ)^s * rowCover h r) := by
  apply summable_of_prime_power_bound hs (A := 2) (by norm_num)
    (fun r => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (rowCover_nonneg h r))
  · simp [Real.zero_rpow hs₀.ne']
  · simp [rowCover]
  · intro a b hc
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), rowCover_mul h hc]
    ring
  · intro p k
    let q : ℝ := p.val
    let C : ℝ := if 5 ≤ p.val then 5 / q else q^17
    have hq : 0 < q := by dsimp [q]; exact_mod_cast p.property.pos
    have hq₁ : 1 ≤ q := by dsimp [q]; exact_mod_cast p.property.pos
    have hC : 0 ≤ C := by unfold C; split <;> positivity
    have hpow : rowCover h (p.val^(k+1)) =
        primeCoverMass h p (k+1) + (if k+1 ≤ 4 then q^(-10 : ℤ) else 0) := by
      unfold rowCover
      rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero _), p.property.primeFactors, Finset.prod_singleton,
        p.property.factorization_pow, Finsupp.single_eq_same, rowCoverFactor,
        dite_eq_left p.property, ite_eq_right (Nat.succ_ne_zero _)]
      cases p
      rfl
    have hprim : primeCoverMass h p (k+1) ≤ C / q^(k+1) := by
      refine (primeCoverMass_le h p (Nat.succ_pos k)).trans_eq ?_
      unfold C q
      split
      · rw [pow_succ, div_div, mul_comm (p.val : ℝ)]
      · rfl
    have hnprim : (if k+1 ≤ 4 then q^(-10 : ℤ) else 0) ≤ C / q^(k+1) := by
      split_ifs with hk
      · have hpow10 : q^(k+1) ≤ q^4 := pow_le_pow_right₀ hq₁ hk
        have hpow5 : q^5 ≤ q^10 := pow_le_pow_right₀ hq₁ (by decide)
        have hpow4 : q^4 ≤ q^10 := pow_le_pow_right₀ hq₁ (by decide)
        unfold C
        split
        · rw [zpow_neg, ← one_div, div_div]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          rw [one_mul]
          have h := mul_le_mul_of_nonneg_left hpow10 hq.le
          rw [← pow_succ' q 4] at h
          exact h.trans (hpow5.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
        · rw [zpow_neg, ← one_div]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          rw [one_mul]
          exact (hpow10.trans hpow4).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq₁))
      · exact div_nonneg hC (by positivity)
    rw [hpow, Nat.cast_pow]
    change (q^(k+1))^s * _ ≤ 2 * C * (q^(s-1))^(k+1)
    refine (mul_le_mul_of_nonneg_left (add_le_add hprim hnprim) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast_mul hq.le, sub_mul, one_mul,
      mul_comm s, Real.rpow_sub hq, Real.rpow_natCast]
    ring

def rowDivisors (r : ℕ) : Finset ℕ :=
  r.divisors.filter (fun d => Squarefree (r/d))

/-- Absolute row mass is summable with r^σ for every 0 < σ < 1. -/
theorem summable_weighted_rowMass (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p) {σ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ < 1) :
    Summable (fun r : ℕ => (r : ℝ)^σ *
      ∑ d ∈ rowDivisors r, rowMass h r d) := by
  let η := (1-σ)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨C, hC, hdiv⟩ := divisor_subpower hη
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun d _ => rowMass_nonneg h r d))) (fun r => ?_)
    ((summable_weighted_rowCover h (show 0 < σ + η by positivity)
      (show σ + η < 1 by unfold η; linarith)).mul_left C)
  by_cases hr : r = 0
  · simp [hr, Real.zero_rpow hσ.ne', Real.zero_rpow (show σ + η ≠ 0 by positivity)]
  let D := rowDivisors r
  have hcard : D.card ≤ r.divisors.card := Finset.card_filter_le _ _
  change (r : ℝ)^σ * (∑ d ∈ D, rowMass h r d) ≤ _
  calc
    _ ≤ (r : ℝ)^σ * ∑ _d ∈ D, rowCover h r := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hm, hsf⟩ := Finset.mem_filter.mp (show d ∈ r.divisors.filter
        (fun d => Squarefree (r/d)) from hd)
      exact rowMass_le_rowCover h hs hr (Nat.mem_divisors.mp hm).1 hsf
    _ ≤ (r : ℝ)^σ * ((C * (r : ℝ)^η) * rowCover h r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((by exact_mod_cast hcard : (D.card : ℝ) ≤ (r.divisors.card : ℝ)).trans
          (hdiv r hr)) (rowCover_nonneg h r)) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hr)]
      ring

end Conductor
