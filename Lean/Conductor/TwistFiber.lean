module

public import Conductor.AxisCount
public import Conductor.Twist
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Multiplicity in v2 Proposition 3.1, including the two signs of B. -/

@[expose] public noncomputable section

namespace Conductor.PrimitiveModel

def Regular (E : PrimitiveModel) : Prop := E.val.A ≠ 0 ∧ E.val.B ≠ 0

def twistKey (E : PrimitiveModel) : ℚ × ℕ := (E.val.ratio,E.val.outsideTwistFactor)

private theorem cross_cubes {E D : PrimitiveModel} (hE : Regular E) (hD : Regular D)
    (hu : E.val.ratio = D.val.ratio) :
    E.val.A^3 * D.val.B^2 = D.val.A^3 * E.val.B^2 := by
  have hn (F : PrimitiveModel) (h : Regular F) : 27*(F.val.B : ℚ)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr h.2))
  have h := (div_eq_div_iff (hn E hE) (hn D hD)).mp hu
  have h' : (E.val.A : ℚ)^3 * D.val.B^2 = (D.val.A : ℚ)^3 * E.val.B^2 := by
    linarith only [h]
  exact_mod_cast h'

private theorem bounds {E : PrimitiveModel} (hE : Regular E) {p : ℕ} (hp : p.Prime) :
    (¬ (4 ≤ E.val.A.natAbs.factorization p ∧ 6 ≤ E.val.B.natAbs.factorization p)) ∧
    (p ∈ E.val.twistPrimes ↔
      2 ≤ E.val.A.natAbs.factorization p ∧ 3 ≤ E.val.B.natAbs.factorization p) := by
  have hv (z : ℤ) (hz : z ≠ 0) (k : ℕ) : (p : ℤ)^k ∣ z ↔ k ≤ z.natAbs.factorization p := by
    rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast,
      hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  constructor
  · simpa only [hv _ hE.1, hv _ hE.2] using E.property.1 p hp
  · rw [ShortModel.twistPrimes, Finset.mem_filter,hv _ hE.1,hv _ hE.2]
    refine and_iff_right_of_imp ?_
    intro h
    apply Finset.mem_union.mpr
    left
    apply Nat.mem_primeFactors.mpr
    exact ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr hE.1)).mpr h.1),Int.natAbs_ne_zero.mpr hE.1⟩

/-- The valuations of B agree since a nonzero shift would change the
twist bit or force a simultaneous fourth and sixth power. -/
theorem eq_of_ratio_twists_sign {E D : PrimitiveModel} (hE : Regular E) (hD : Regular D)
    (hu : E.val.ratio = D.val.ratio) (ht : E.val.twistPrimes = D.val.twistPrimes)
    (hs : E.val.B < 0 ↔ D.val.B < 0) : E = D := by
  have hc := cross_cubes hE hD hu
  have hB : E.val.B.natAbs = D.val.B.natAbs := by
    apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr hE.2) (Int.natAbs_ne_zero.mpr hD.2)
    intro p
    by_cases hp : p.Prime
    · have he := congrArg (fun a : ℤ => a.natAbs.factorization p) hc
      simp only [Int.natAbs_mul, Int.natAbs_pow,
        Nat.factorization_mul (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hE.1))
          (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD.2)),
        Nat.factorization_mul (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD.1))
          (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hE.2)),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
      obtain ⟨h1,h2⟩ := bounds hE hp
      obtain ⟨h3,h4⟩ := bounds hD hp
      rw [ht,h4] at h2
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hb : E.val.B = D.val.B := by
    by_cases he : E.val.B < 0
    · exact (Int.natAbs_inj_of_nonpos_of_nonpos he.le (hs.mp he).le).mp hB
    · exact (Int.natAbs_inj_of_nonneg_of_nonneg (le_of_not_gt he) (le_of_not_gt (mt hs.mpr he))).mp hB
  rw [hb] at hc
  have ha := (Odd.pow_inj (by decide : Odd 3)).mp (mul_right_cancel₀ (pow_ne_zero 2 hD.2) hc)
  exact Subtype.ext (congrArg₂ ShortModel.mk ha hb)

private theorem outside_support (E : PrimitiveModel) :
    E.val.outsideTwistFactor.primeFactors = E.val.outsideTwistPrimes := by
  apply Nat.primeFactors_prod
  intro p hp
  have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  rcases Finset.mem_union.mp hh with h | h <;> exact (Nat.mem_primeFactors.mp h).1

theorem twistKey_card_le (z : ℚ × ℕ) (S : Finset PrimitiveModel)
    (hS : ∀ E ∈ S, Regular E ∧ twistKey E = z) :
    S.card ≤ 2 * 2 ^ (6 * ratRadical z.1).primeFactors.card := by
  let P := (6 * ratRadical z.1).primeFactors
  let code (E : PrimitiveModel) := (decide (E.val.B < 0), E.val.twistPrimes ∩ P)
  have recover (E : PrimitiveModel) (he : E ∈ S) :
      z.2.primeFactors ∪ (code E).2 = E.val.twistPrimes := by
    have hu : E.val.ratio = z.1 := congrArg Prod.fst (hS E he).2
    have hd : E.val.outsideTwistFactor = z.2 := congrArg Prod.snd (hS E he).2
    rw [← hd, outside_support, ShortModel.outsideTwistPrimes,hu]
    exact Finset.sdiff_union_inter _ P
  have ht : (Finset.univ (α := Bool) ×ˢ P.powerset).card = 2 * 2 ^ P.card := by
    simp [Finset.card_product]
  change S.card ≤ 2 * 2 ^ P.card
  rw [← ht]
  apply Finset.card_le_card_of_injOn code
  · exact fun _ _ => Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  intro E hE D hD he
  refine eq_of_ratio_twists_sign (hS E hE).1 (hS D hD).1
    (congrArg Prod.fst ((hS E hE).2.trans (hS D hD).2.symm)) ?_ ?_
  · rw [← recover E hE,← recover D hD,he]
  · exact decide_eq_decide.mp (congrArg Prod.fst he)

theorem twist_multiplicity {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℚ × ℕ, ∀ S : Finset PrimitiveModel,
      (∀ E ∈ S, Regular E ∧ twistKey E = z) →
      (S.card : ℝ) ≤ C * (ratHeight z.1 : ℝ)^δ := by
  let e := δ / 3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC,h⟩ := exists_six_pow_card_primeFactors_le he
  refine ⟨2 * C * 12^e,by positivity,?_⟩
  intro z S hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨E,hE⟩
  · rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity
  have hr := (hS E hE).1
  have hu : E.val.ratio = z.1 := congrArg Prod.fst (hS E hE).2
  have hR := ratRadical_le _ (E.val.ratio_ne_zero hr.1 hr.2)
    (E.val.ratio_ne_one E.property.2 hr.2)
  rw [hu] at hR
  let r := 6 * ratRadical z.1
  have hr0 : r ≠ 0 := (Nat.mul_pos (by decide : 0 < 6) (ratRadical_pos _)).ne'
  have hrr : (r:ℝ) ≤ 12 * (ratHeight z.1 : ℝ)^3 := by
    exact_mod_cast (show r ≤ 12 * ratHeight z.1 ^ 3 by unfold r; omega)
  calc
    _ ≤ 2 * (2:ℝ)^r.primeFactors.card := by exact_mod_cast twistKey_card_le z S hS
    _ ≤ 2 * (C * (r:ℝ)^e) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 6) _).trans (h r hr0))
      (by norm_num)
    _ ≤ 2 * (C * (12 * (ratHeight z.1 : ℝ)^3)^e) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrr he.le) hC.le)
      (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
        show ((3:ℕ):ℝ) * e = δ by unfold e; push_cast; ring]
      ring

end Conductor.PrimitiveModel
