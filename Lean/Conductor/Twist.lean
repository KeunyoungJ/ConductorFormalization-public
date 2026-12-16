module

public import Conductor.ContentValuation
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor

/-- The primes dividing the reduced numerator, denominator or numerator minus denominator. -/
def ratioPrimes (u : ℚ) : Finset ℕ :=
  u.num.natAbs.primeFactors ∪ u.den.primeFactors ∪ (u.num - (u.den : ℤ)).natAbs.primeFactors

def ratRadical (u : ℚ) : ℕ := ∏ p ∈ ratioPrimes u, p

private theorem prime_of_mem_ratioPrimes {u : ℚ} {p : ℕ} (h : p ∈ ratioPrimes u) : p.Prime := by
  simp only [ratioPrimes, Finset.mem_union, Nat.mem_primeFactors] at h
  rcases h with (h | h) | h <;> exact h.1

theorem ratRadical_pos (u : ℚ) : 0 < ratRadical u :=
  Finset.prod_pos fun _ hp => (prime_of_mem_ratioPrimes hp).pos

theorem primeFactors_ratRadical (u : ℚ) : (ratRadical u).primeFactors = ratioPrimes u :=
  Nat.primeFactors_prod fun _ hp => prime_of_mem_ratioPrimes hp

/-- The three reduced coordinates give the radical bound in the moment argument. -/
theorem ratRadical_le (u : ℚ) (hu : u ≠ 0) (hu₁ : u ≠ 1) :
    ratRadical u ≤ 2 * ratHeight u ^ 3 := by
  have hnum : u.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu)
  have hden := u.den_nz
  have hdiff : (u.num - (u.den : ℤ)).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply hu₁
    have h' := sub_eq_zero.mp h
    rw [← Rat.num_div_den u, h', Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr hden)]
  have hdvd : ratRadical u ∣ u.num.natAbs * u.den * (u.num - (u.den : ℤ)).natAbs := by
    have heq : ratioPrimes u =
        (u.num.natAbs * u.den * (u.num - (u.den : ℤ)).natAbs).primeFactors := by
      rw [Nat.primeFactors_mul (mul_ne_zero hnum hden) hdiff, Nat.primeFactors_mul hnum hden]
      rfl
    rw [ratRadical, heq]
    exact Nat.prod_primeFactors_dvd _
  have htriangle : (u.num - (u.den : ℤ)).natAbs ≤ 2 * ratHeight u := by
    rw [sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg, Int.natAbs_natCast, two_mul]
    exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    _ ≤ u.num.natAbs * u.den * (u.num - (u.den : ℤ)).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hnum hden) hdiff)) hdvd
    _ ≤ ratHeight u * ratHeight u * (2 * ratHeight u) :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)) htriangle
    _ = _ := by ring

namespace ShortModel

theorem content_mul_ratio_num (E : ShortModel) (hB : E.B ≠ 0) :
    E.ratio.num * (E.content : ℤ) = -4 * E.A ^ 3 := by
  rw [E.ratio_num hB]
  apply Int.ediv_mul_cancel
  apply Int.dvd_natAbs.mp
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Int.natCast_dvd_natCast.mpr E.content_dvd_numerator

theorem content_mul_ratio_den (E : ShortModel) (hB : E.B ≠ 0) :
    (E.ratio.den : ℤ) * (E.content : ℤ) = 27 * E.B ^ 2 := by
  have h := Nat.div_mul_cancel E.content_dvd_denominator
  rw [← E.ratio_den hB] at h
  have hc := congrArg (fun n : ℕ => (n : ℤ)) h
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_pow_two] using hc

theorem content_mul_ratio_diff (E : ShortModel) (hB : E.B ≠ 0) :
    (E.ratio.num - (E.ratio.den : ℤ)) * (E.content : ℤ) = -E.F := by
  rw [sub_mul, E.content_mul_ratio_num hB, E.content_mul_ratio_den hB, F]
  ring

/-- A prime of the reduced triple above 3 divides A, B or F. -/
theorem dvd_A_or_B_or_F_of_mem_ratioPrimes (E : ShortModel) (hB : E.B ≠ 0)
    {p : ℕ} (hp5 : 5 ≤ p) (hm : p ∈ ratioPrimes E.ratio) :
    (p : ℤ) ∣ E.A ∨ (p : ℤ) ∣ E.B ∨ (p : ℤ) ∣ E.F := by
  have hp := prime_of_mem_ratioPrimes hm
  have hpz := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬p ∣ 2 := fun h => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
  have h3 : ¬p ∣ 3 := fun h => (show ¬p ≤ 3 by omega) (Nat.le_of_dvd (by decide) h)
  have h4 : ¬(p : ℤ) ∣ -4 := by
    rw [dvd_neg, show (4 : ℤ) = (4 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (4 : ℕ) = 2 ^ 2 by decide]
    exact fun h => h2 (hp.dvd_of_dvd_pow h)
  have h27 : ¬(p : ℤ) ∣ 27 := by
    rw [show (27 : ℤ) = (27 : ℕ) by rfl, Int.natCast_dvd_natCast,
      show (27 : ℕ) = 3 ^ 3 by decide]
    exact fun h => h3 (hp.dvd_of_dvd_pow h)
  simp only [ratioPrimes, Finset.mem_union, Nat.mem_primeFactors] at hm
  rcases hm with (h | h) | h
  · left
    have hn := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h.2.1)
    have hprod := dvd_mul_of_dvd_left hn (E.content : ℤ)
    rw [E.content_mul_ratio_num hB, hpz.dvd_mul] at hprod
    exact hpz.dvd_of_dvd_pow (hprod.resolve_left h4)
  · right; left
    have hn := Int.natCast_dvd_natCast.mpr h.2.1
    have hprod := dvd_mul_of_dvd_left hn (E.content : ℤ)
    rw [E.content_mul_ratio_den hB, hpz.dvd_mul] at hprod
    exact hpz.dvd_of_dvd_pow (hprod.resolve_left h27)
  · right; right
    have hn := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h.2.1)
    have hprod := dvd_mul_of_dvd_left hn (E.content : ℤ)
    rw [E.content_mul_ratio_diff hB, dvd_neg] at hprod
    exact hprod

/-- The primes that may be removed as a quadratic twist. -/
def twistPrimes (E : ShortModel) : Finset ℕ :=
  (E.A.natAbs.primeFactors ∪ E.B.natAbs.primeFactors).filter fun p =>
    (p : ℤ) ^ 2 ∣ E.A ∧ (p : ℤ) ^ 3 ∣ E.B

def twistFactor (E : ShortModel) : ℕ := ∏ p ∈ E.twistPrimes, p

/-- The twist primes outside 6R(u). -/
def outsideTwistPrimes (E : ShortModel) : Finset ℕ :=
  E.twistPrimes \ (6 * ratRadical E.ratio).primeFactors

def outsideTwistFactor (E : ShortModel) : ℕ := ∏ p ∈ E.outsideTwistPrimes, p

private theorem prime_of_mem_twistPrimes {E : ShortModel} {p : ℕ} (h : p ∈ E.twistPrimes) :
    p.Prime := by
  simp only [twistPrimes, Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors] at h
  exact h.1.elim And.left And.left

theorem outsideTwistFactor_pos (E : ShortModel) : 0 < E.outsideTwistFactor :=
  Finset.prod_pos fun _ hp => (prime_of_mem_twistPrimes (Finset.mem_sdiff.mp hp).1).pos

theorem outsideTwistFactor_dvd_twistFactor (E : ShortModel) :
    E.outsideTwistFactor ∣ E.twistFactor :=
  Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

theorem twistFactor_dvd_six_mul_radical_mul_outsideTwistFactor (E : ShortModel) :
    E.twistFactor ∣ 6 * ratRadical E.ratio * E.outsideTwistFactor := by
  let P := (6 * ratRadical E.ratio).primeFactors
  have hSplit := Finset.prod_sdiff (f := id) (Finset.inter_subset_right (s₁ := P) (s₂ := E.twistPrimes))
  rw [Finset.sdiff_inter_self_right] at hSplit
  simp only [id_eq] at hSplit
  change (∏ p ∈ E.twistPrimes, p) ∣ 6 * ratRadical E.ratio * (∏ p ∈ E.twistPrimes \ P, p)
  rw [← hSplit, mul_comm (6 * ratRadical E.ratio)]
  exact mul_dvd_mul_left _
    ((Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left).trans (Nat.prod_primeFactors_dvd _))

private theorem radical_mul_outside_factorization (E : ShortModel) (p : ℕ) :
    (ratRadical E.ratio * E.outsideTwistFactor).factorization p =
      if p ∈ ratioPrimes E.ratio ∪ E.outsideTwistPrimes then 1 else 0 := by
  have hdisj : Disjoint (ratioPrimes E.ratio) E.outsideTwistPrimes := by
    rw [Finset.disjoint_left]
    intro n hn hm
    have hR := Nat.mem_primeFactors.mp (primeFactors_ratRadical E.ratio ▸ hn)
    apply (Finset.mem_sdiff.mp hm).2
    exact Nat.mem_primeFactors.mpr
      ⟨hR.1, dvd_mul_of_dvd_right hR.2.1 6, mul_ne_zero (by decide) hR.2.2⟩
  have hprime {n : ℕ} (hn : n ∈ ratioPrimes E.ratio ∪ E.outsideTwistPrimes) : n.Prime :=
    (Finset.mem_union.mp hn).elim prime_of_mem_ratioPrimes
      (fun hm => prime_of_mem_twistPrimes (Finset.mem_sdiff.mp hm).1)
  rw [ratRadical, outsideTwistFactor, ← Finset.prod_union hdisj,
    Nat.factorization_prod_apply (fun n hn => (hprime hn).ne_zero)]
  calc
    _ = ∑ x ∈ ratioPrimes E.ratio ∪ E.outsideTwistPrimes, if x = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [(hprime hn).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ p fun _ => 1

private theorem dvd_A_or_B_or_F_of_radical_or_outside (E : ShortModel) (hB : E.B ≠ 0)
    {p : ℕ} (hp5 : 5 ≤ p) (hm : p ∈ ratioPrimes E.ratio ∪ E.outsideTwistPrimes) :
    (p : ℤ) ∣ E.A ∨ (p : ℤ) ∣ E.B ∨ (p : ℤ) ∣ E.F := by
  rcases Finset.mem_union.mp hm with hr | ht
  · exact E.dvd_A_or_B_or_F_of_mem_ratioPrimes hB hp5 hr
  · have ht' := (Finset.mem_sdiff.mp ht).1
    have hd := (Finset.mem_filter.mp ht').2.1
    exact Or.inl ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)

/-- The integer divisibility underlying v2 equation (6). The two conditions on N
are the prime support and additive cases of the tame conductor rule. -/
theorem content_radical_twist_dvd (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hBad : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ E.F → p ∣ N)
    (hAdd : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ E.A → (p : ℤ) ∣ E.B → p ^ 2 ∣ N) :
    E.content * (ratRadical E.ratio * E.outsideTwistFactor) ∣
      (6 ^ 14 : ℕ) * (E.A.natAbs * E.B.natAbs) * N := by
  have hA' := Int.natAbs_ne_zero.mpr hA
  have hB' := Int.natAbs_ne_zero.mpr hB
  have hD := E.outsideTwistFactor_pos.ne'
  have hR := (ratRadical_pos E.ratio).ne'
  have hg := (E.content_pos hB).ne'
  have h6 : (6 : ℕ) ^ 14 ≠ 0 := by decide
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hg (mul_ne_zero hR hD))
    (mul_ne_zero (mul_ne_zero h6 (mul_ne_zero hA' hB')) hN)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hg (mul_ne_zero hR hD),
      Nat.factorization_mul (mul_ne_zero h6 (mul_ne_zero hA' hB')) hN,
      Nat.factorization_mul h6 (mul_ne_zero hA' hB'), Nat.factorization_mul hA' hB']
    simp only [Finsupp.add_apply, E.radical_mul_outside_factorization]
    by_cases hp5 : 5 ≤ p
    · by_cases ha : (p : ℤ) ∣ E.A
      · by_cases hb : (p : ℤ) ∣ E.B
        · have h₂ := (hp.pow_dvd_iff_le_factorization hN).mp (hAdd p hp hp5 ha hb)
          have hg' := E.factorization_content_le_of_five_le hE hA hB hp hp5
          split_ifs <;> omega
        · have hb0 := Nat.factorization_eq_zero_of_not_dvd
            (fun h : p ∣ E.B.natAbs => hb (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
          have ha1 := (hp.dvd_iff_one_le_factorization hA').mp
            (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ha))
          rw [E.factorization_content_of_five_le hA hB hp5, hb0, mul_zero, min_zero]
          split_ifs <;> omega
      · have ha0 := Nat.factorization_eq_zero_of_not_dvd
          (fun h : p ∣ E.A.natAbs => ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
        rw [E.factorization_content_of_five_le hA hB hp5, ha0, mul_zero, zero_min]
        split_ifs with hm
        · rcases (E.dvd_A_or_B_or_F_of_radical_or_outside hB hp5 hm).resolve_left ha with hb | hF
          · have h₁ := (hp.dvd_iff_one_le_factorization hB').mp
              (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hb))
            omega
          · have h₁ := (hp.dvd_iff_one_le_factorization hN).mp (hBad p hp hp5 hF)
            omega
        · omega
    · have h23 : p = 2 ∨ p = 3 := by
        have h4 : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
        have := hp.two_le
        omega
      have h13 := E.factorization_content_le_of_two_or_three hE hA hB h23
      have h14 : 14 ≤ ((6 : ℕ) ^ 14).factorization p := by
        have h₁ : p ∣ 6 := by rcases h23 with rfl | rfl <;> decide
        exact (hp.pow_dvd_iff_le_factorization h6).mp (pow_dvd_pow_of_dvd h₁ 14)
      split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem coeff_prod_le_height_rpow (E : ShortModel) :
    (E.A.natAbs : ℝ) * (E.B.natAbs : ℝ) ≤ (E.height : ℝ) ^ (5 / 6 : ℝ) := by
  have ha : (E.A.natAbs : ℝ) ^ 3 ≤ (E.height : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left (E.A.natAbs ^ 3) (by decide : 0 < 4)).trans
      (le_max_left (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2))
  have hb : (E.B.natAbs : ℝ) ^ 2 ≤ (E.height : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left (E.B.natAbs ^ 2) (by decide : 0 < 27)).trans
      (le_max_right (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2))
  have ha' := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hb' := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    Real.rpow_one] at ha'
  rw [← Real.rpow_natCast_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one] at hb'
  calc
    _ ≤ (E.height : ℝ) ^ (1 / 3 : ℝ) * (E.height : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul ha' hb' (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), show
      (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num]

/-- The height-to-conductor estimate following the integer divisibility in v2 §3. -/
theorem height_rpow_div_le (E : ShortModel) (hE : E.IsPrimitive)
    (hA : E.A ≠ 0) (hB : E.B ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hBad : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ E.F → p ∣ N)
    (hAdd : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ E.A → (p : ℤ) ∣ E.B → p ^ 2 ∣ N) :
    (E.height : ℝ) ^ (1 / 6 : ℝ) / (N : ℝ) ≤
      (6 : ℝ) ^ 14 * ratHeight E.ratio / ((ratRadical E.ratio : ℝ) * E.outsideTwistFactor) := by
  let H : ℝ := E.height
  let rd : ℝ := (ratRadical E.ratio : ℝ) * E.outsideTwistFactor
  have hH : 0 < H := by
    have hh := E.height_eq_content_mul_ratHeight hB
    rw [show H = (E.height : ℝ) by rfl, hh]
    exact_mod_cast Nat.mul_pos (E.content_pos hB) (ratHeight_pos E.ratio)
  have hrd : 0 < rd := by
    unfold rd
    exact mul_pos (Nat.cast_pos.mpr (ratRadical_pos _)) (Nat.cast_pos.mpr E.outsideTwistFactor_pos)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have h₁ : (E.content : ℝ) * rd ≤ (6 : ℝ) ^ 14 * ((E.A.natAbs : ℝ) * E.B.natAbs) * N := by
    unfold rd
    exact_mod_cast Nat.le_of_dvd
      (show 0 < (6 ^ 14 : ℕ) * (E.A.natAbs * E.B.natAbs) * N from
        Nat.mul_pos (Nat.mul_pos (by decide)
          (Nat.mul_pos (Int.natAbs_pos.mpr hA) (Int.natAbs_pos.mpr hB))) (Nat.pos_of_ne_zero hN))
      (E.content_radical_twist_dvd hE hA hB hN hBad hAdd)
  have h₂ : (E.content : ℝ) * rd ≤ (6 : ℝ) ^ 14 * H ^ (5 / 6 : ℝ) * N :=
    h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left E.coeff_prod_le_height_rpow (by norm_num)) hN'.le)
  have hU : H = (E.content : ℝ) * ratHeight E.ratio := by
    unfold H
    exact_mod_cast E.height_eq_content_mul_ratHeight hB
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0 : ℝ) ≤ ratHeight E.ratio by positivity)
  rw [show (E.content : ℝ) * rd * (ratHeight E.ratio : ℝ) = H * rd by
    rw [hU]; ring] at h₃
  change H ^ (1 / 6 : ℝ) / (N : ℝ) ≤ (6 : ℝ) ^ 14 * ratHeight E.ratio / rd
  apply (div_le_div_iff₀ hN' hrd).mpr
  apply le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hH (5 / 6 : ℝ))
  calc
    _ = H * rd := by
      rw [← mul_assoc, ← Real.rpow_add hH, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := by
      convert h₃ using 1
      ring

end ShortModel
end Conductor
