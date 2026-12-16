module

public import Conductor.GlobalConductor
public import Conductor.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Lemmas

/-! The exceptional-axis bound of v2, §3. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Classical
namespace Conductor.PrimitiveModel

private theorem axis_support (E : PrimitiveModel)
    (p : ℕ) (hp : p ∈ E.axisCoefficient.natAbs.primeFactors) :
    p ∈ E.axisRadical.primeFactors ∨ p ∈ ({2,3} : Finset ℕ) := by
  obtain ⟨hp', _, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases h5 : 5 ≤ p
  · left
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp', Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp,h5⟩), ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.ne_zero
  · have h2 := hp'.two_le
    have h4 : p ≠ 4 := fun he => (show ¬Nat.Prime 4 by decide) (he ▸ hp')
    simp
    omega


private theorem axis_fiber_bound (N : PrimitiveModel → ℕ) (X : ℝ) (r : ℕ)
    (hfinite : (exceptional N X).Finite) :
    {E ∈ exceptional N X | E.axisRadical = r}.ncard ≤ 144 * 6 ^ r.primeFactors.card := by
  let S : Set PrimitiveModel := {E ∈ exceptional N X | E.axisRadical = r}
  let U := r.primeFactors ∪ ({2,3} : Finset ℕ)
  let C := Bool × Bool × (U → Fin 6)
  let f (E : S) : C :=
    (decide (E.val.val.A = 0), decide (E.val.axisCoefficient < 0),
      fun p => ⟨E.val.axisCoefficient.natAbs.factorization p.val,
        axis_factorization_lt_six E.val E.property.1.2 p.val⟩)
  have hf : Function.Injective f := by
    intro E D he
    apply Subtype.ext
    have ha0 : E.val.val.A = 0 ↔ D.val.val.A = 0 := by
      have hh := congrArg (fun x : C => x.1) he
      exact decide_eq_decide.mp hh
    have hs : E.val.axisCoefficient < 0 ↔ D.val.axisCoefficient < 0 := by
      have hh := congrArg (fun x : C => x.2.1) he
      exact decide_eq_decide.mp hh
    have hn (F : S) : F.val.axisCoefficient.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (axisCoefficient_nonzero F.val F.property.1.2)
    have hsup (F : S) : F.val.axisCoefficient.natAbs.primeFactors ⊆ U := by
      intro p hp
      have hh := axis_support F.val p hp
      rw [F.property.2] at hh
      exact Finset.mem_union.mpr hh
    have hv : E.val.axisCoefficient.natAbs = D.val.axisCoefficient.natAbs := by
      apply Nat.eq_of_factorization_eq (hn E) (hn D)
      intro p
      by_cases hp : p ∈ U
      · exact congrArg (fun x : C => (x.2.2 ⟨p,hp⟩).val) he
      · have hz (F : S) : F.val.axisCoefficient.natAbs.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (fun hmem => hp (hsup F hmem))
        rw [hz E, hz D]
    have hz : E.val.axisCoefficient = D.val.axisCoefficient := by
      by_cases hE : E.val.axisCoefficient < 0
      · exact (Int.natAbs_inj_of_nonpos_of_nonpos hE.le (hs.mp hE).le).mp hv
      · exact (Int.natAbs_inj_of_nonneg_of_nonneg (le_of_not_gt hE) (le_of_not_gt (mt hs.mpr hE))).mp hv
    apply Subtype.ext
    by_cases heA : E.val.val.A = 0
    · have hdA := ha0.mp heA
      exact congrArg₂ ShortModel.mk (heA.trans hdA.symm) (by simpa [axisCoefficient, heA, hdA] using hz)
    · have hdA := mt ha0.mpr heA
      exact congrArg₂ ShortModel.mk (by simpa [axisCoefficient, heA, hdA] using hz)
        ((E.property.1.2.resolve_left heA).trans (D.property.1.2.resolve_left hdA).symm)
  have hS : S.Finite := hfinite.subset (fun _ h => h.1)
  let := hS.fintype
  have hc := Fintype.card_le_of_injective f hf
  calc
    S.ncard = Fintype.card S := (Set.fintypeCard_eq_ncard _).symm
    _ ≤ Fintype.card C := hc
    _ = 4 * 6 ^ U.card := by simp [C, Fintype.card_pi, ← mul_assoc]
    _ ≤ 144 * 6 ^ r.primeFactors.card := by
      have hU : U.card ≤ r.primeFactors.card + 2 := by
        exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (by decide) _)
      calc
        _ ≤ 4 * 6 ^ (r.primeFactors.card + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hU)
        _ = _ := by rw [pow_add]; ring

private theorem prod_rpow_nat (S : Finset ℕ) (e : ℝ) :
    ∏ p ∈ S, (p : ℝ)^e = (↑(∏ p ∈ S, p) : ℝ)^e := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

theorem exists_six_pow_card_primeFactors_le {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, r ≠ 0 → (6 : ℝ)^r.primeFactors.card ≤ C * (r : ℝ)^e := by
  obtain ⟨L, hL⟩ := exists_nat_ge ((6 : ℝ)^e⁻¹)
  refine ⟨(6 : ℝ)^L, by positivity, fun r hr => ?_⟩
  let S := r.primeFactors
  let lo := S.filter (· < L)
  let hi := S.filter (fun p => ¬ p < L)
  have hlo : lo.card ≤ L := by
    rw [← Finset.card_range L]
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hprod : (6 : ℝ)^S.card = (6 : ℝ)^lo.card * (6 : ℝ)^hi.card := by
    simpa only [Finset.prod_const, S, lo, hi] using
      (Finset.prod_filter_mul_prod_filter_not S (· < L) (fun _ => (6 : ℝ))).symm
  change (6 : ℝ)^S.card ≤ _
  rw [hprod]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hlo) _ (by positivity) (by positivity)
  have ht : ∀ p ∈ hi, (6 : ℝ) ≤ (p : ℝ)^e := by
    intro p hp
    have hpL : (L : ℝ) ≤ p := by exact_mod_cast le_of_not_gt (Finset.mem_filter.mp hp).2
    calc
      _ = ((6 : ℝ)^e⁻¹)^e := by rw [Real.rpow_inv_rpow (by norm_num) he.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hL.trans hpL) he.le
  calc
    (6 : ℝ)^hi.card = ∏ _p ∈ hi, (6 : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ hi, (p : ℝ)^e := Finset.prod_le_prod₀ (by simp) ht
    _ ≤ _ := by
      rw [prod_rpow_nat]
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ he.le
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr)
        ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd r))

/-- The exceptional classes contribute O(X^(1/2+ε)) for every ε>0. -/
theorem exceptional_isBigO_of_tame (N : PrimitiveModel → ℕ)
    (hN : ∀ E, 0 < N E)
    (hAdd : ∀ (E : PrimitiveModel) (p : ℕ), p.Prime → 5 ≤ p →
      (p : ℤ) ∣ E.val.A → (p : ℤ) ∣ E.val.B → p ^ 2 ∣ N E)
    {ε : ℝ} (hε : 0 < ε) :
    (fun X => ((exceptional N X).ncard : ℝ)) =O[atTop] fun X : ℝ => X ^ (1/2 + ε) := by
  obtain ⟨C, hC, hCb⟩ := exists_six_pow_card_primeFactors_le (show 0 < 2*ε by positivity)
  refine Asymptotics.isBigO_iff.mpr ⟨288*C, (eventually_ge_atTop (1 : ℝ)).mono fun X hX => ?_⟩
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  let R := Real.sqrt X
  have hR : 1 ≤ R := (Real.le_sqrt (by norm_num) hX0).mpr (by simpa using hX)
  let D := (exceptional_finite_of_tame N X hN hAdd).toFinset
  let T := Finset.range (⌊R⌋₊+1)
  have hrange (E : PrimitiveModel) (hE : E ∈ D) : axisRadical E ∈ T := by
    have hm := (Set.Finite.mem_toFinset _).mp hE
    have hd := axisRadical_sq_dvd N E hm.2 (hN E).ne' (hAdd E)
    have he : (axisRadical E : ℝ)^2 ≤ X :=
      (by exact_mod_cast Nat.le_of_dvd (hN E) hd : (axisRadical E : ℝ)^2 ≤ N E).trans (le_of_lt hm.1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((Real.le_sqrt (by positivity) hX0).mpr he)))
  have hf (r : ℕ) (hr : r ∈ T) :
      (((D.filter fun E => axisRadical E = r).card : ℕ) : ℝ) ≤ 144 * C * R^(2*ε) := by
    by_cases hz : r = 0
    · subst r
      have he : D.filter (fun E => axisRadical E = 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro E _
        exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
          (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.ne_zero)
      rw [he, Finset.card_empty, Nat.cast_zero]
      positivity
    · have he : {E ∈ exceptional N X | E.axisRadical = r} =
          ((D.filter fun E => axisRadical E = r) : Set PrimitiveModel) := by
        ext E
        simp [D]
      have hb := axis_fiber_bound N X r (exceptional_finite_of_tame N X hN hAdd)
      rw [he, Set.ncard_coe_finset] at hb
      have hr' : (r : ℝ) ≤ R :=
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr) : (r : ℝ) ≤ ⌊R⌋₊).trans
          (Nat.floor_le (zero_le_one.trans hR))
      calc
        _ ≤ 144 * (6 : ℝ)^r.primeFactors.card := by exact_mod_cast hb
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hCb r hz).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hr' (by positivity)) hC.le)) (by norm_num)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hX0 _)]
  have hcard : (exceptional N X).ncard = D.card := Set.ncard_eq_toFinset_card _ _
  rw [hcard, Finset.card_eq_sum_card_fiberwise (f := axisRadical) (t := T) hrange, Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ T, 144 * C * R^(2*ε) := Finset.sum_le_sum hf
    _ ≤ (2*R) * (144*C*R^(2*ε)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [T]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (zero_le_one.trans hR)
      linarith
    _ = _ := by
      have hRpow : R = X^(1/2 : ℝ) := Real.sqrt_eq_rpow X
      rw [hRpow, ← Real.rpow_mul hX0, show (1 / 2 : ℝ)*(2*ε) = ε by ring,
        Real.rpow_add (zero_lt_one.trans_le hX)]
      ring

theorem exceptional_conductor_isBigO (h : ArithmeticInputs) {ε : ℝ} (hε : 0 < ε) :
    (fun X => ((exceptional (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
      fun X : ℝ => X ^ (1/2 + ε) :=
  exceptional_isBigO_of_tame (conductor h ∘ classOf)
    (fun E => conductor_pos _ E (conductor_dvd h E)) (sq_dvd_conductor h) hε

end Conductor.PrimitiveModel
