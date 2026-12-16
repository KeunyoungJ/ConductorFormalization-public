module

public import Conductor.UniformCover
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Summability of the proportions of the uniform congruence cover. -/

@[expose] public noncomputable section

open scoped Classical
open Finset

namespace Conductor

def weightedCover (h : ArithmeticInputs) (s : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)^s * coverMass h r

theorem weightedCover_nonneg (h : ArithmeticInputs) (s : ℝ) (r : ℕ) :
    0 ≤ weightedCover h s r :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (coverMass_nonneg h r)

private theorem weightedCover_mul (h : ArithmeticInputs) (s : ℝ) {m n : ℕ} (hc : m.Coprime n) :
    weightedCover h s (m*n) = weightedCover h s m * weightedCover h s n := by
  unfold weightedCover
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), coverMass_mul h hc]
  ring

private def coverCoeff (p : Nat.Primes) : ℝ := if 5 ≤ p.val then 5 / p.val else (p.val : ℝ)^17

private theorem coverCoeff_nonneg (p : Nat.Primes) : 0 ≤ coverCoeff p := by
  unfold coverCoeff
  split <;> positivity

private theorem weightedCover_pow_le (h : ArithmeticInputs) (s : ℝ) (p : Nat.Primes)
    {k : ℕ} (hk : 0 < k) :
    weightedCover h s (p.val^k) ≤ coverCoeff p * ((p.val : ℝ)^(s-1))^k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hc := primeCoverMass_le h p hk
  unfold weightedCover
  rw [coverMass_prime_pow, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (pow_nonneg hp.le _) _)).trans ?_
  have he : ((p.val : ℝ)^(s-1))^k = ((p.val : ℝ)^k)^s / (p.val : ℝ)^k := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast_mul hp.le, sub_mul, one_mul,
      mul_comm s, Real.rpow_sub hp, Real.rpow_natCast]
  rw [he]
  unfold coverCoeff
  split <;> rename_i hh
  · rw [pow_succ]
    field_simp
    exact le_rfl
  · field_simp
    exact le_rfl

private theorem cover_ratio_lt_one (s : ℝ) (hs : s < 1) (p : Nat.Primes) :
    (p.val : ℝ)^(s-1) < 1 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : s-1 < 0)

theorem summable_weighted_prime (h : ArithmeticInputs) (s : ℝ) (hs : s < 1) (p : Nat.Primes) :
    Summable (fun k : ℕ => weightedCover h s (p.val^k)) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => weightedCover_nonneg ..)
    (fun k => weightedCover_pow_le h s p (Nat.succ_pos k)) ?_
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (cover_ratio_lt_one s hs p))).mul_left _

def coverTail (h : ArithmeticInputs) (s : ℝ) (p : Nat.Primes) : ℝ :=
  ∑' k : ℕ, weightedCover h s (p.val^(k+1))

theorem coverTail_nonneg (h : ArithmeticInputs) (s : ℝ) (p : Nat.Primes) :
    0 ≤ coverTail h s p := tsum_nonneg (fun _ => weightedCover_nonneg ..)

private theorem coverTail_le (h : ArithmeticInputs) (s : ℝ) (hs : s < 1) (p : Nat.Primes) :
    coverTail h s p ≤ coverCoeff p * (p.val : ℝ)^(s-1) / (1-(2 : ℝ)^(s-1)) := by
  let R := (p.val : ℝ)^(s-1)
  let Q := (2 : ℝ)^(s-1)
  have hQ : Q < 1 := cover_ratio_lt_one s hs ⟨2, Nat.prime_two⟩
  have hQ0 : 0 ≤ Q := by unfold Q; positivity
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hRQ : R ≤ Q := by
    apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.property.two_le)
    linarith
  have hg := (summable_geometric_of_lt_one hQ0 hQ).mul_left (coverCoeff p * R)
  have ht := (summable_nat_add_iff 1).mpr (summable_weighted_prime h s hs p)
  refine (ht.tsum_le_tsum (fun k => ?_) hg).trans_eq ?_
  · exact (weightedCover_pow_le h s p (Nat.succ_pos k)).trans (by
      change coverCoeff p * R^(k+1) ≤ coverCoeff p * R * Q^k
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRQ _) (mul_nonneg (coverCoeff_nonneg _) hR0))
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hQ0 hQ, ← div_eq_mul_inv]

theorem summable_coverTail (h : ArithmeticInputs) (s : ℝ) (hs : s < 1) :
    Summable (coverTail h s) := by
  have hQ : (2 : ℝ)^(s-1) < 1 := cover_ratio_lt_one s hs ⟨2, Nat.prime_two⟩
  let C := 5 / (1-(2 : ℝ)^(s-1))
  have hh := (Real.summable_nat_rpow.mpr (show s-2 < -1 by linarith)).mul_left C
  refine (hh.comp_injective Subtype.val_injective).of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine (Set.Finite.subset ((Set.finite_lt_nat 5).preimage Subtype.val_injective.injOn) ?_)
  intro p hp
  by_contra hh₅
  have hl : 5 ≤ p.val := not_lt.mp hh₅
  exact hp (by
    rw [Real.norm_of_nonneg (coverTail_nonneg h s p)]
    refine (coverTail_le h s hs p).trans_eq ?_
    unfold coverCoeff C
    simp only [Function.comp_apply]
    rw [ite_eq_left hl, show s-2 = (s-1)-1 by ring,
      Real.rpow_sub (by exact_mod_cast p.property.pos : 0 < (p.val : ℝ)) (s-1) 1, Real.rpow_one]
    ring)

/-- Summable nonnegative prime tails bound the multiplicative sum by their
exponential. This applies to both the original cover and the row masses. -/
theorem summable_of_prime_power_tails {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hz : f 0 = 0) (hone : f 1 = 1)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    (hprime : ∀ p : Nat.Primes, Summable (fun k : ℕ => f (p.val^k)))
    (htail : Summable (fun p : Nat.Primes => ∑' k : ℕ, f (p.val^(k+1)))) : Summable f := by
  let primeTail (p : Nat.Primes) : ℝ := ∑' k : ℕ, f (p.val^(k+1))
  refine summable_of_sum_le hf
    (c := Real.exp (∑' p, primeTail p)) fun D => ?_
  let D' := D.erase 0
  let P := D'.biUnion Nat.primeFactors
  have hsub : ∀ r ∈ D', r ∈ Nat.factoredNumbers P := by
    intro r hr
    have hh := Finset.mem_erase.mp hr
    exact Nat.mem_factoredNumbers_of_primeFactors_subset hh.1
      (fun p hp => Finset.mem_biUnion.mpr ⟨r,hr,hp⟩)
  let lift (r : D') : Nat.factoredNumbers P := ⟨r.val, hsub r.val r.property⟩
  have hinj : Function.Injective lift := fun _ _ he =>
    Subtype.ext (congrArg (fun z : Nat.factoredNumbers P => z.val) he)
  have hD : ∑ r ∈ D, f r = ∑ r ∈ D', f r := by
    by_cases hh : 0 ∈ D
    · rw [← Finset.sum_erase_add _ _ hh, hz, add_zero]
    · rw [show D' = D from Finset.erase_eq_of_notMem hh]
  have hprimeNorm {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simpa only [Real.norm_of_nonneg (hf _)] using hprime ⟨p,hp⟩
  have hProd := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hone (fun hc => hmul hc) hprimeNorm P
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hr).1
  let emb : P ↪ Nat.Primes := ⟨fun p => ⟨p.val, hP p.val p.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Nat.Primes => z.val) h)⟩
  let PP := P.attach.map emb
  calc
    _ = ∑ r ∈ D'.attach.image lift, f r.val := by
      rw [hD, Finset.sum_image hinj.injOn]
      exact (Finset.sum_attach D' _).symm
    _ ≤ ∑' r : Nat.factoredNumbers P, f r.val :=
      hProd.1.of_norm.sum_le_tsum _ (fun _ _ => hf _)
    _ = ∏ p ∈ PP, (1 + primeTail p) := by
      rw [hProd.2.tsum_eq, Finset.filter_true_of_mem hP]
      unfold PP
      rw [Finset.prod_map]
      conv_lhs => rw [← Finset.prod_attach P (fun p => ∑' k : ℕ, f (p^k))]
      apply Finset.prod_congr rfl
      intro p _
      have he := (hprime ⟨p.val, hP p.val p.property⟩).sum_add_tsum_nat_add 1
      change (∑' k : ℕ, f (p.val^k)) = 1 + ∑' k : ℕ, f (p.val^(k+1))
      simpa [hone] using he.symm
    _ ≤ Real.exp (∑ p ∈ PP, primeTail p) :=
      Real.prod_one_add_le_exp_sum PP (fun _ => tsum_nonneg (fun _ => hf _))
    _ ≤ _ := Real.exp_le_exp.mpr
      (htail.sum_le_tsum PP (fun _ _ => tsum_nonneg (fun _ => hf _)))

/-- The summability assertion of v2, Lemma 4.1. -/
theorem summable_weighted_coverMass (h : ArithmeticInputs) {s : ℝ} (hs0 : 0 < s) (hs : s < 1) :
    Summable (fun r : ℕ => (r : ℝ)^s * coverMass h r) := by
  change Summable (weightedCover h s)
  apply summable_of_prime_power_tails (weightedCover_nonneg h s) ?_ ?_
    (weightedCover_mul h s) (summable_weighted_prime h s hs) (summable_coverTail h s hs)
  · simp [weightedCover, Real.zero_rpow hs0.ne']
  · simp [weightedCover, coverMass_one]

/-- A uniform O(p^(s-2)) bound on the geometric tails at the tame primes
suffices for the multiplicative sum. The two wild prime tails may be larger. -/
theorem summable_of_prime_power_bound {f : ℕ → ℝ} {s A : ℝ}
    (hs : s < 1) (hA : 0 ≤ A)
    (hn : ∀ n, 0 ≤ f n) (hz : f 0 = 0) (ho : f 1 = 1)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    (hb : ∀ (p : Nat.Primes) (k : ℕ), f (p.val^(k+1)) ≤
      A * (if 5 ≤ p.val then 5 / (p.val : ℝ) else (p.val : ℝ)^17) *
        ((p.val : ℝ)^(s-1))^(k+1)) : Summable f := by
  let Q := (2 : ℝ)^(s-1)
  have hQ : Q < 1 := cover_ratio_lt_one s hs ⟨2, Nat.prime_two⟩
  have hQ₀ : 0 ≤ Q := by unfold Q; positivity
  have hpQ (p : Nat.Primes) : (p.val : ℝ)^(s-1) ≤ Q :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.property.two_le) (by linarith)
  let F (p : Nat.Primes) := A * coverCoeff p * (p.val : ℝ)^(s-1)
  have hg (p : Nat.Primes) : Summable (fun k : ℕ => F p * Q^k) :=
    (summable_geometric_of_lt_one hQ₀ hQ).mul_left _
  have hf (p : Nat.Primes) (k : ℕ) : f (p.val^(k+1)) ≤ F p * Q^k := by
    refine (hb p k).trans ?_
    change A * coverCoeff p * ((p.val : ℝ)^(s-1))^(k+1) ≤ _
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hpQ p) _)
      (mul_nonneg (mul_nonneg hA (coverCoeff_nonneg p)) (by positivity))
  have hsum (p : Nat.Primes) : Summable (fun k : ℕ => f (p.val^(k+1))) :=
    Summable.of_nonneg_of_le (fun _ => hn _) (hf p) (hg p)
  refine summable_of_prime_power_tails hn hz ho hmul
    (fun p => (summable_nat_add_iff 1).mp (hsum p)) ?_
  let D := A * 5 / (1-Q)
  have hD := (Real.summable_nat_rpow.mpr (show s-2 < -1 by linarith)).mul_left D
  refine (hD.comp_injective Subtype.val_injective).of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine (Set.Finite.subset ((Set.finite_lt_nat 5).preimage Subtype.val_injective.injOn) ?_)
  intro p hbig
  by_contra hsmall
  apply hbig
  have hp5 : 5 ≤ p.val := Nat.le_of_not_gt hsmall
  have htail : (∑' k : ℕ, f (p.val^(k+1))) ≤ F p / (1-Q) := by
    rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hQ₀ hQ, ← tsum_mul_left]
    exact (hsum p).tsum_le_tsum (hf p) (hg p)
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => hn _))]
  refine htail.trans_eq ?_
  unfold F coverCoeff D
  simp only [Function.comp_apply, ite_eq_left hp5]
  rw [show s-2 = (s-1)-1 by ring,
    Real.rpow_sub (by exact_mod_cast p.property.pos : 0 < (p.val : ℝ)) (s-1) 1,
    Real.rpow_one]
  ring

end Conductor
