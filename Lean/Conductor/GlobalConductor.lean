module

public import Conductor.Classes
public import Conductor.LocalExponent
public import Conductor.LocalReduction
public import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega

/-! Assemble the local exponents using the unique primitive short representative.
The bound on the minimal discriminant controls the support even at 2 and 3. -/

@[expose] public noncomputable section

open WeierstrassCurve

namespace Conductor

abbrev ArithmeticInputs := ∀ (p : ℕ) [Fact p.Prime], Local.ArithmeticInput p

namespace PrimitiveModel

variable (h : ArithmeticInputs) (E : PrimitiveModel)

private theorem disc_ne_zero : E.val.equationDiscriminant ≠ 0 :=
  mul_ne_zero (by decide : (-16 : ℤ) ≠ 0) E.property.2

private theorem delta_ne_zero (p : ℕ) [Fact p.Prime] : (E.val.padicCurve p).Δ ≠ 0 := by
  rw [ShortModel.padicCurve_Δ, Int.cast_ne_zero]
  exact disc_ne_zero E

/-- Exponent extended by zero to nonprimes for use in a finite product. -/
def localIndex (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    Local.exponent p (h p) (E.val.padicCurve p)
  else 0

theorem localIndex_eq (p : ℕ) [hp : Fact p.Prime] :
    localIndex h E p = Local.exponent p (h p) (E.val.padicCurve p) := by
  rw [localIndex, dite_eq_left hp.out]

theorem localIndex_spec (p : ℕ) [Fact p.Prime] :
    Local.HasExponent p (E.val.padicCurve p) (localIndex h E p) ∧
      localIndex h E p ≤ Local.conductorBound p := by
  rw [localIndex_eq]
  exact Local.exponent_spec p (h p) _ (delta_ne_zero E p)

/-- v2, §3, (tame). On the bad locus, p ∣ A implies p ∣ B. -/
theorem localIndex_tame {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    localIndex h E p =
      if (p : ℤ) ∣ E.val.F then (if (p : ℤ) ∣ E.val.A then 2 else 1) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf, hb⟩ := localIndex_spec h E p
  rw [Local.conductorBound_of_five_le hp5] at hb
  have hm := E.val.padicCurve_isMinimal_of_five_le p E.property.1 hp5
  have hs := hf.2 1 (by simpa only [one_smul] using hm)
  rw [one_smul] at hs
  split
  · rename_i hF
    split
    · rename_i hA
      obtain ⟨s, _, he⟩ := hs.2.2
        ((E.val.padicCurve_hasAdditiveReduction_iff p E.property.1 hp5).mpr
          ⟨hA, E.val.dvd_B_of_dvd_F_of_dvd_A p hp5 hF hA⟩)
      omega
    · rename_i hA
      exact hs.2.1 ((E.val.padicCurve_hasMultiplicativeReduction_iff p E.property.1 hp5).mpr
        ⟨hF, hA⟩)
  · rename_i hF
    exact hs.1 ((E.val.padicCurve_hasGoodReduction_iff p E.property.1 hp5).mpr hF)

theorem localIndex_le (p : ℕ) :
    localIndex h E p ≤ E.val.equationDiscriminant.natAbs.factorization p := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨C, hC⟩ := (E.val.padicCurve p).exists_isMinimal ℤ_[p]
    have hle := (h p).oggSaito _ _ (localIndex_spec h E p).1 C hC
    have hdiff := E.val.valuation_Δ_sub_minimal p E.property.1 E.property.2 C hC
    rw [ShortModel.padicCurve_valuation_Δ] at hdiff
    rw [Nat.factorization_def _ hp]
    change localIndex h E p ≤ padicValInt p E.val.equationDiscriminant
    split at hdiff <;> omega
  · simp [localIndex, hp]

/-- The support is contained in the prime divisors of the equation discriminant. -/
def conductorProduct : ℕ :=
  ∏ p ∈ E.val.equationDiscriminant.natAbs.primeFactors, p ^ localIndex h E p

private theorem factor_ne_zero (p : ℕ)
    (hp : p ∈ E.val.equationDiscriminant.natAbs.primeFactors) : p ^ localIndex h E p ≠ 0 :=
  pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero

theorem conductorProduct_ne_zero : conductorProduct h E ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (factor_ne_zero h E)

theorem factorization_conductorProduct (p : ℕ) :
    (conductorProduct h E).factorization p = localIndex h E p := by
  rw [conductorProduct, Nat.factorization_prod_apply (factor_ne_zero h E)]
  by_cases hp : p.Prime
  · rw [Finset.sum_eq_single p, hp.factorization_pow, Finsupp.single_eq_same]
    · intro q hq hqp
      rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow, Finsupp.single_apply, ite_eq_right hqp]
    · intro hm
      have hz : E.val.equationDiscriminant.natAbs.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp hm
      rw [hp.factorization_pow, Finsupp.single_eq_same]
      exact Nat.eq_zero_of_le_zero ((localIndex_le h E p).trans hz.le)
  · rw [show localIndex h E p = 0 by simp [localIndex, hp]]
    apply Finset.sum_eq_zero
    intro q hq
    have hq' := (Nat.mem_primeFactors.mp hq).1
    have hqp : q ≠ p := fun e => hp (e ▸ hq')
    rw [hq'.factorization_pow, Finsupp.single_apply, ite_eq_right hqp]

end PrimitiveModel

open PrimitiveModel

/-- The conductor of a rational class, computed on its unique primitive short model. -/
def conductor (h : ArithmeticInputs) (c : RationalClass) : ℕ :=
  conductorProduct h ((Equiv.ofBijective classOf classOf_bijective).symm c)

variable (h : ArithmeticInputs) (E : PrimitiveModel)

theorem conductor_classOf : conductor h E.classOf = conductorProduct h E := by
  let e := Equiv.ofBijective classOf classOf_bijective
  change conductorProduct h (e.symm (e E)) = _
  rw [e.symm_apply_apply]

theorem conductor_factorization (p : ℕ) :
    (conductor h E.classOf).factorization p = localIndex h E p := by
  rw [conductor_classOf, factorization_conductorProduct]

theorem conductor_dvd : conductor h E.classOf ∣ E.val.equationDiscriminant.natAbs := by
  rw [conductor_classOf]
  apply (Nat.factorization_le_iff_dvd (conductorProduct_ne_zero h E)
    (Int.natAbs_ne_zero.mpr (PrimitiveModel.disc_ne_zero E))).mp
  intro p
  rw [factorization_conductorProduct]
  exact localIndex_le h E p

theorem prime_dvd_conductor {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hF : (p : ℤ) ∣ E.val.F) : p ∣ conductor h E.classOf := by
  have hn : conductor h E.classOf ≠ 0 :=
    (conductor_pos (conductor h ∘ classOf) E (conductor_dvd h E)).ne'
  rw [← pow_one p, hp.pow_dvd_iff_le_factorization hn, conductor_factorization,
      localIndex_tame h E hp hp5, ite_eq_left hF]
  split <;> decide

theorem sq_dvd_conductor (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ E.val.A) (hB : (p : ℤ) ∣ E.val.B) : p ^ 2 ∣ conductor h E.classOf := by
  have hF : (p : ℤ) ∣ E.val.F :=
    dvd_add (dvd_mul_of_dvd_right (hA.trans (dvd_pow_self _ (by decide))) _)
      (dvd_mul_of_dvd_right (hB.trans (dvd_pow_self _ (by decide))) _)
  have hn : conductor h E.classOf ≠ 0 :=
    (conductor_pos (conductor h ∘ classOf) E (conductor_dvd h E)).ne'
  rw [hp.pow_dvd_iff_le_factorization hn, conductor_factorization, localIndex_tame h E hp hp5,
    ite_eq_left hF, ite_eq_left hA]

theorem ratio_factorization (p : ℕ) :
    (discriminantRatio (conductor h ∘ classOf) E).factorization p =
      E.val.equationDiscriminant.natAbs.factorization p - localIndex h E p := by
  rw [discriminantRatio, Function.comp_apply, Nat.factorization_div (conductor_dvd h E),
    Finsupp.tsub_apply, conductor_factorization]

end Conductor
