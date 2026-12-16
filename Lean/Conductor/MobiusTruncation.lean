module

public import Conductor.BoxLattice
public import Conductor.Primitive
public import Conductor.DivisorBound
public import Conductor.RatioTail
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The divisor sum in the current manuscript's §4, with the scale recorded
alongside the unique primitive representative. -/

@[expose] public noncomputable section

open scoped Classical

namespace Conductor

open PrimitiveModel

namespace ShortModel

theorem height_scale (E : ShortModel) (s : ℕ) :
    (E.scale (s : ℤ)).height = s ^ 12 * E.height := by
  simp only [height, scale, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [← Nat.mul_max_mul_left]
  congr 1 <;> ring

theorem natAbs_F_le_twice_height (E : ShortModel) : E.F.natAbs ≤ 2 * E.height := by
  unfold F height
  refine (Int.natAbs_add_le _ _).trans ?_
  simpa only [Int.natAbs_mul, Int.natAbs_pow, (show (4 : ℤ).natAbs = 4 by decide),
    (show (27 : ℤ).natAbs = 27 by decide), two_mul] using
    Nat.add_le_add (le_max_left (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2))
      (le_max_right (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2))

end ShortModel

/-- A nonsingular short equation represented by a primitive equation and its
positive integral scale. -/
abbrev ScaledModel := PrimitiveModel × {s : ℕ // 0 < s}

namespace ScaledModel

def equation (E : ScaledModel) : ShortModel :=
  E.1.val.scale (E.2.val : ℤ)

theorem equation_nonsingular (E : ScaledModel) : E.equation.IsNonsingular := by
  have hs : (E.2.val : ℤ) ≠ 0 := by exact_mod_cast E.2.property.ne'
  change E.equation.F ≠ 0
  rw [equation, ShortModel.F_scale]
  exact mul_ne_zero (pow_ne_zero _ hs) E.1.property.2

private theorem equation_injective : Function.Injective equation := by
  intro E G he
  have hs : (E.2.val : ℚ) ≠ 0 := by exact_mod_cast E.2.property.ne'
  have ht : (G.2.val : ℚ) ≠ 0 := by exact_mod_cast G.2.property.ne'
  have ha := congrArg ShortModel.A he
  have hb := congrArg ShortModel.B he
  change (E.2.val : ℤ) ^ 4 * E.1.val.A = (G.2.val : ℤ) ^ 4 * G.1.val.A at ha
  change (E.2.val : ℤ) ^ 6 * E.1.val.B = (G.2.val : ℤ) ^ 6 * G.1.val.B at hb
  have ha' : (E.2.val : ℚ) ^ 4 * (E.1.val.A : ℚ) =
      (G.2.val : ℚ) ^ 4 * (G.1.val.A : ℚ) := by exact_mod_cast ha
  have hb' : (E.2.val : ℚ) ^ 6 * (E.1.val.B : ℚ) =
      (G.2.val : ℚ) ^ 6 * (G.1.val.B : ℚ) := by exact_mod_cast hb
  have hp : E.1.val = G.1.val := by
    apply ShortModel.eq_of_isPrimitive_of_rat_scale E.1.property.1 G.1.property.1
      (div_ne_zero hs ht)
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ht), mul_comm _ ((G.2.val : ℚ)^4)]
      exact ha'.symm
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ht), mul_comm _ ((G.2.val : ℚ)^6)]
      exact hb'.symm
  have hF := congrArg ShortModel.F he
  simp only [equation, ShortModel.F_scale, ← hp] at hF
  have hpow := mul_right_cancel₀ E.1.property.2 hF
  have hscale : E.2.val ^ 12 = G.2.val ^ 12 := by exact_mod_cast hpow
  exact Prod.ext (Subtype.ext hp) (Subtype.ext (Nat.pow_left_injective (by decide : 12 ≠ 0) hscale))

/-- Every nonsingular integer short equation has a unique positive scale and
primitive representative. -/
def equivEquation : ScaledModel ≃ {W : ShortModel // W.IsNonsingular} :=
  Equiv.ofBijective (fun E => ⟨E.equation, E.equation_nonsingular⟩) (by
    refine ⟨fun _ _ h => equation_injective (congrArg Subtype.val h), ?_⟩
    intro W
    obtain ⟨P, hp, hn, s, hs, hW⟩ := W.val.exists_primitive_scale W.property
    exact ⟨(⟨P, hp, hn⟩, ⟨s, hs⟩), Subtype.ext hW.symm⟩)

variable (N : PrimitiveModel → ℕ)

/-- Discriminant-to-conductor ratio on the scaled equation. -/
def ratio (E : ScaledModel) : ℕ := E.2.val ^ 12 * discriminantRatio N E.1

theorem ratio_mul (E : ScaledModel) (hd : N E.1 ∣ E.1.val.equationDiscriminant.natAbs) :
    ratio N E * N E.1 = 16 * E.equation.F.natAbs := by
  rw [ratio, mul_assoc, discriminantRatio_mul N E.1 hd, equation, ShortModel.F_scale,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  ring

end ScaledModel

/-- Primitivity at every prime whose fourth power divides the divisor (d). -/
def divisorPrimitive (W : ShortModel) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 4 ∣ d →
    ¬ ((p : ℤ) ^ 4 ∣ W.A ∧ (p : ℤ) ^ 6 ∣ W.B)

open ScaledModel

theorem divisorPrimitive_ratio_iff (N : PrimitiveModel → ℕ) (E : ScaledModel) :
    divisorPrimitive E.equation (ratio N E) ↔ E.2.val = 1 := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs
    have hp4 : p ^ 4 ∣ E.2.val ^ 12 :=
      (pow_dvd_pow_of_dvd hps 4).trans (pow_dvd_pow _ (by decide))
    have hpz : (p : ℤ) ∣ (E.2.val : ℤ) := Int.natCast_dvd_natCast.mpr hps
    exact h p hp (hp4.trans (dvd_mul_right _ _))
      ⟨(pow_dvd_pow_of_dvd hpz 4).trans (dvd_mul_right _ _),
       (pow_dvd_pow_of_dvd hpz 6).trans (dvd_mul_right _ _)⟩
  · intro hs p hp _
    change ¬ ((p : ℤ) ^ 4 ∣ (E.2.val : ℤ) ^ 4 * E.1.val.A ∧
      (p : ℤ) ^ 6 ∣ (E.2.val : ℤ) ^ 6 * E.1.val.B)
    simpa [hs] using E.1.property.1 p hp

/-- The summand indicator, before multiplication by the Möbius coefficient. -/
def divisorIndicator (W : ShortModel) (X : ℝ) (d : ℕ) : ℝ :=
  if divisorPrimitive W d ∧ (16 : ℝ) * W.F.natAbs < (d : ℝ) * X then 1 else 0

/-- The inner sum over divisors of (r). -/
def mobiusWeight (W : ShortModel) (X : ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) * divisorIndicator W X d

theorem sum_mobiusWeight (W : ShortModel) (X : ℝ) {q : ℕ} (hq : 0 < q) :
    ∑ r ∈ q.divisors, mobiusWeight W X r = divisorIndicator W X q := by
  apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr _ q hq
  intro n _
  exact Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i : ℝ) * divisorIndicator W X j)

/-- Exact inversion before truncating the outer divisor sum, eq:inversion. -/
theorem sum_mobiusWeight_ratio (N : PrimitiveModel → ℕ) (E : ScaledModel) (X : ℝ)
    (hd : N E.1 ∣ E.1.val.equationDiscriminant.natAbs) :
    ∑ r ∈ (ratio N E).divisors, mobiusWeight E.equation X r =
      if E.2.val = 1 ∧ (N E.1 : ℝ) < X then 1 else 0 := by
  have hq : 0 < ratio N E :=
    Nat.mul_pos (pow_pos E.2.property _) (discriminantRatio_pos N E.1 hd)
  have hmul : (ratio N E : ℝ) * (N E.1 : ℝ) = 16 * (E.equation.F.natAbs : ℝ) := by
    exact_mod_cast ratio_mul N E hd
  have hqr : 0 < (ratio N E : ℝ) := by exact_mod_cast hq
  simp only [sum_mobiusWeight _ _ hq, divisorIndicator, divisorPrimitive_ratio_iff N E, ← hmul,
    mul_lt_mul_iff_right₀ hqr]

/-- The height box away from the axes, in scaled coordinates. -/
def scaledBox (Z : ℝ) : Set ScaledModel :=
  {E | (E.equation.height : ℝ) ≤ Z ∧ E.equation.A ≠ 0 ∧ E.equation.B ≠ 0}

theorem finite_scaledBox (Z : ℝ) : (scaledBox Z).Finite :=
  Set.Finite.of_injOn (f := equation) (fun _ h => h.1) equation_injective.injOn
    (finite_shortHeightBox Z)

/-- The sum S(X,Q) of §4 over nonsingular equations off the axes. -/
def mobiusTruncatedSum (N : PrimitiveModel → ℕ) (X Q : ℝ) : ℝ :=
  ∑ E ∈ (finite_scaledBox (X * Q)).toFinset,
    ∑ r ∈ (ratio N E).divisors.filter (fun r : ℕ => (r : ℝ) ≤ Q), mobiusWeight E.equation X r

/-- The finite count T_{r,d} in the original equation coordinates via the
bijection with scaled models. -/
def rowCount (N : PrimitiveModel → ℕ) (X Q : ℝ) (r d : ℕ) : ℕ :=
  ((finite_scaledBox (X * Q)).toFinset.filter fun E => r ∣ ratio N E ∧
    divisorPrimitive E.equation d ∧ (16 : ℝ) * E.equation.F.natAbs < (d : ℝ) * X).card

/-- Exchange the order of the three finite sums in eq:S-lattice. -/
theorem mobiusTruncatedSum_eq_sum_rowCount (N : PrimitiveModel → ℕ) (X Q : ℝ)
    (hQ : 0 ≤ Q) (hN : ∀ E, N E ∣ E.val.equationDiscriminant.natAbs) :
    mobiusTruncatedSum N X Q =
      ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ d ∈ r.divisors,
        (ArithmeticFunction.moebius (r / d) : ℝ) * rowCount N X Q r d := by
  let S := (finite_scaledBox (X * Q)).toFinset
  let R := Finset.Icc 1 ⌊Q⌋₊
  have hcut (E : ScaledModel) : ((ratio N E).divisors.filter (fun r : ℕ => (r : ℝ) ≤ Q)) =
      R.filter (fun r => r ∣ ratio N E) := by
    have hn : ratio N E ≠ 0 :=
      (Nat.mul_pos (pow_pos E.2.property _) (discriminantRatio_pos N E.1 (hN E.1))).ne'
    ext r
    simp only [R, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    rw [Nat.le_floor_iff hQ]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), hle⟩, hd⟩
    · rintro ⟨⟨_, hle⟩, hd⟩
      exact ⟨⟨hd, hn⟩, hle⟩
  unfold mobiusTruncatedSum
  simp_rw [hcut, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have heq (E : ScaledModel) : (if r ∣ ratio N E then mobiusWeight E.equation X r else 0) =
      ∑ d ∈ r.divisors, if r ∣ ratio N E ∧ divisorPrimitive E.equation d ∧
        (16 : ℝ) * E.equation.F.natAbs < (d : ℝ) * X
        then (ArithmeticFunction.moebius (r / d) : ℝ) else 0 := by
    by_cases hd : r ∣ ratio N E
    · simp only [hd, true_and, ite_true, mobiusWeight, divisorIndicator, mul_ite, mul_one, mul_zero]
    · simp [hd]
  simp_rw [heq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [rowCount]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The primitive off-axis portion of the conductor count in the height box. -/
def regularBox (N : PrimitiveModel → ℕ) (X Z : ℝ) : Set PrimitiveModel :=
  {E ∈ below N X | (E.val.height : ℝ) ≤ Z ∧ E.val.A ≠ 0 ∧ E.val.B ≠ 0}

private theorem ncard_regularBox (N : PrimitiveModel → ℕ) (X Z : ℝ) :
    ({E ∈ scaledBox Z | E.2.val = 1 ∧ (N E.1 : ℝ) < X} : Set ScaledModel).ncard =
      (regularBox N X Z).ncard := by
  apply Set.BijOn.ncard_eq (f := Prod.fst)
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨hbox, hs, hn⟩ := hE
    have he : equation E = E.1.val := by simp [equation, ShortModel.scale, hs]
    rcases hbox with ⟨hh, ha, hb⟩
    rw [he] at hh ha hb
    exact ⟨hn, hh, ha, hb⟩
  · intro E hE G hG he
    exact Prod.ext he (Subtype.ext (hE.2.1.trans hG.2.1.symm))
  · intro E hE
    let G : ScaledModel := (E, ⟨1, Nat.one_pos⟩)
    refine ⟨G, ⟨?_, rfl, hE.1⟩, rfl⟩
    have he : G.equation = E.val := by simp [G, equation, ShortModel.scale]
    change (G.equation.height : ℝ) ≤ Z ∧ G.equation.A ≠ 0 ∧ G.equation.B ≠ 0
    rw [he]
    exact hE.2

/-- The signed difference inside the box is the sum over omitted divisors. -/
theorem regularBox_sub_mobiusTruncatedSum (N : PrimitiveModel → ℕ) (X Q : ℝ)
    (hd : ∀ E, N E ∣ E.val.equationDiscriminant.natAbs) :
    ((regularBox N X (X * Q)).ncard : ℝ) - mobiusTruncatedSum N X Q =
      ∑ E ∈ (finite_scaledBox (X * Q)).toFinset,
        ∑ r ∈ (ratio N E).divisors.filter (fun r : ℕ => Q < (r : ℝ)),
          mobiusWeight E.equation X r := by
  let S := (finite_scaledBox (X * Q)).toFinset
  have hcount : ((regularBox N X (X * Q)).ncard : ℝ) =
      ∑ E ∈ S, if E.2.val = 1 ∧ (N E.1 : ℝ) < X then 1 else 0 := by
    rw [← ncard_regularBox, Finset.sum_boole]
    congr 1
    have hset : ({E ∈ scaledBox (X * Q) | E.2.val = 1 ∧ (N E.1 : ℝ) < X} : Set ScaledModel) =
        ↑(S.filter (fun E => E.2.val = 1 ∧ (N E.1 : ℝ) < X)) := by
      ext E
      simp [S]
    rw [hset, Set.ncard_coe_finset]
  rw [hcount, mobiusTruncatedSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E _
  rw [← sum_mobiusWeight_ratio N E X (hd E.1)]
  have hsplit := Finset.sum_filter_add_sum_filter_not ((ratio N E).divisors)
    (fun r : ℕ => (r : ℝ) ≤ Q) (mobiusWeight E.equation X)
  rw [← hsplit]
  simp only [not_le, add_sub_cancel_left]

/-- A surviving summand can contain at most four powers of a prime from the scale. -/
theorem dvd_scale_four_mul_ratio (N : PrimitiveModel → ℕ) (E : ScaledModel)
    {r d : ℕ} (hq : 0 < discriminantRatio N E.1)
    (hr : r ∣ ratio N E) (hd : d ∣ r) (hdpos : 0 < d)
    (hsq : Squarefree (r / d)) (hprim : divisorPrimitive E.equation d) :
    r ∣ E.2.val ^ 4 * discriminantRatio N E.1 := by
  have hR : 0 < ratio N E := Nat.mul_pos (pow_pos E.2.property _) hq
  have hrpos := Nat.pos_of_dvd_of_pos hr hR
  have hquot : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hrpos hd) hdpos
  have hs := E.2.property.ne'
  have hprod := Nat.div_mul_cancel hd
  apply (Nat.factorization_prime_le_iff_dvd hrpos.ne'
    (mul_ne_zero (pow_ne_zero _ hs) hq.ne')).mp
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero _ hs) hq.ne', Nat.factorization_pow]
  change r.factorization p ≤ 4 * E.2.val.factorization p + (discriminantRatio N E.1).factorization p
  by_cases hps : p ∣ E.2.val
  · have hpz : (p : ℤ) ∣ (E.2.val : ℤ) := Int.natCast_dvd_natCast.mpr hps
    have hsmall : d.factorization p < 4 := by
      by_contra! hge
      exact hprim p hp ((hp.pow_dvd_iff_le_factorization hdpos.ne').mpr hge)
        ⟨(pow_dvd_pow_of_dvd hpz 4).trans (dvd_mul_right _ _),
         (pow_dvd_pow_of_dvd hpz 6).trans (dvd_mul_right _ _)⟩
    have hsf := (Nat.squarefree_iff_factorization_le_one hquot.ne').mp hsq p
    have hfactor := congrArg (fun n : ℕ => n.factorization p) hprod
    change (r / d * d).factorization p = r.factorization p at hfactor
    rw [Nat.factorization_mul hquot.ne' hdpos.ne'] at hfactor
    change (r / d).factorization p + d.factorization p = r.factorization p at hfactor
    have hscale : 1 ≤ E.2.val.factorization p :=
      (hp.dvd_iff_one_le_factorization hs).mp hps
    omega
  · have hrle := (Nat.factorization_le_iff_dvd hrpos.ne' hR.ne').mpr hr p
    change r.factorization p ≤ (ratio N E).factorization p at hrle
    rw [ratio, Nat.factorization_mul (pow_ne_zero _ hs) hq.ne', Nat.factorization_pow] at hrle
    simpa [Nat.factorization_eq_zero_of_not_dvd hps] using hrle

/-- For \(r>Q\), a surviving term belongs to the ratio tail at two scaled cutoffs. -/
theorem mobius_summand_cutoffs (N : PrimitiveModel → ℕ) (E : ScaledModel) {X Q : ℝ}
    {r d : ℕ} (hdvd : N E.1 ∣ E.1.val.equationDiscriminant.natAbs)
    (hX : 0 < X) (hQ : Q < (r : ℝ)) (hr : r ∈ (ratio N E).divisors)
    (hd : d ∈ r.divisors)
    (hterm : (ArithmeticFunction.moebius (r / d) : ℝ) *
      divisorIndicator E.equation X d ≠ 0) :
    (N E.1 : ℝ) < X / (E.2.val : ℝ) ^ 8 ∧
      (Q / (32 * (E.2.val : ℝ) ^ 4)) * N E.1 < E.1.val.height := by
  have hμ : ArithmeticFunction.moebius (r / d) ≠ 0 := by
    intro hzero
    exact hterm (by simp [hzero])
  have hcond : divisorPrimitive E.equation d ∧
      (16 : ℝ) * E.equation.F.natAbs < (d : ℝ) * X := by
    by_contra hfalse
    exact hterm (by simp only [divisorIndicator, ite_eq_right hfalse, mul_zero])
  let s : ℝ := E.2.val
  let q : ℝ := discriminantRatio N E.1
  have hs : 0 < s := by dsimp [s]; exact_mod_cast E.2.property
  have hq₀ := discriminantRatio_pos N E.1 hdvd
  have hq : 0 < q := by dsimp [q]; exact_mod_cast hq₀
  have hcap := dvd_scale_four_mul_ratio N E hq₀ (Nat.mem_divisors.mp hr).1
    (Nat.mem_divisors.mp hd).1 (Nat.pos_of_mem_divisors hd)
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ) hcond.1
  have hrle : (r : ℝ) ≤ s ^ 4 * q := by
    dsimp [s, q]
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (pow_pos E.2.property _) hq₀) hcap
  have hdle : (d : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hr) (Nat.mem_divisors.mp hd).1
  have hmul : s ^ 12 * q * (N E.1 : ℝ) = 16 * E.equation.F.natAbs := by
    dsimp [s, q]
    exact_mod_cast (show E.2.val ^ 12 * discriminantRatio N E.1 * N E.1 = _ from
      ratio_mul N E hdvd)
  have hmul₀ : q * (N E.1 : ℝ) = 16 * E.1.val.F.natAbs := by
    dsimp [q]
    exact_mod_cast discriminantRatio_mul N E.1 hdvd
  have hheight : (E.1.val.F.natAbs : ℝ) ≤ 2 * E.1.val.height := by
    exact_mod_cast E.1.val.natAbs_F_le_twice_height
  have hN : 0 < (N E.1 : ℝ) := by exact_mod_cast conductor_pos N E.1 hdvd
  constructor
  · apply (lt_div_iff₀ (pow_pos hs _)).mpr
    apply (lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ s ^ 4 * q))
    calc
      s ^ 4 * q * ((N E.1 : ℝ) * s ^ 8) = 16 * E.equation.F.natAbs := by rw [← hmul]; ring
      _ < (d : ℝ) * X := hcond.2
      _ ≤ s ^ 4 * q * X := mul_le_mul_of_nonneg_right (hdle.trans hrle) hX.le
  · have hQ' : Q < s ^ 4 * q := hQ.trans_le hrle
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 32 * s ^ 4)).mpr
    calc
      Q * N E.1 < (s ^ 4 * q) * N E.1 := mul_lt_mul_of_pos_right hQ' hN
      _ = s ^ 4 * (16 * E.1.val.F.natAbs) := by rw [← hmul₀]; ring
      _ ≤ (E.1.val.height : ℝ) * (32 * s ^ 4) := by
        nlinarith only [mul_le_mul_of_nonneg_left hheight (by positivity : 0 ≤ 16 * s ^ 4)]

private theorem abs_mobiusWeight_le (W : ShortModel) (X : ℝ) (r : ℕ) :
    |mobiusWeight W X r| ≤ r.divisors.card := by
  rw [mobiusWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ r.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      have hμ : |(ArithmeticFunction.moebius (r / d) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
      unfold divisorIndicator
      split <;> simp [hμ]
    _ = _ := by simp

private def omittedWeight (N : PrimitiveModel → ℕ) (X Q : ℝ) (E : ScaledModel) : ℝ :=
  ∑ r ∈ (ratio N E).divisors.filter (fun r : ℕ => Q < (r : ℝ)),
    mobiusWeight E.equation X r

private theorem abs_omittedWeight_le (N : PrimitiveModel → ℕ) (X Q : ℝ) (E : ScaledModel) :
    |omittedWeight N X Q E| ≤ ((ratio N E).divisors.card : ℝ)^2 := by
  unfold omittedWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ ((ratio N E).divisors.filter (fun r : ℕ => Q < (r : ℝ))),
        ((ratio N E).divisors.card : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
      have hne := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).2
      exact (abs_mobiusWeight_le _ _ _).trans (by
        exact_mod_cast Finset.card_le_card
          (fun d hd => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hdiv, hne⟩))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (Nat.cast_nonneg _)

private theorem omittedWeight_ne_zero_cutoffs (N : PrimitiveModel → ℕ) (E : ScaledModel)
    {X Q : ℝ} (hX : 0 < X) (hdvd : N E.1 ∣ E.1.val.equationDiscriminant.natAbs)
    (hE : E ∈ scaledBox (X * Q)) (hn : omittedWeight N X Q E ≠ 0) :
    E.1 ∈ regularRatioTail N (X / (E.2.val : ℝ)^8) (Q / (32 * (E.2.val : ℝ)^4)) := by
  have hex : ∃ r ∈ (ratio N E).divisors.filter (fun r : ℕ => Q < (r : ℝ)),
      mobiusWeight E.equation X r ≠ 0 := by
    by_contra! hall
    exact hn (Finset.sum_eq_zero hall)
  obtain ⟨r, hr, hnr⟩ := hex
  have hex' : ∃ d ∈ r.divisors,
      (ArithmeticFunction.moebius (r / d) : ℝ) * divisorIndicator E.equation X d ≠ 0 := by
    by_contra! hall
    exact hnr (Finset.sum_eq_zero hall)
  obtain ⟨d, hd, hnd⟩ := hex'
  obtain ⟨hr, hQ⟩ := Finset.mem_filter.mp hr
  obtain ⟨hconductor, hratio⟩ := mobius_summand_cutoffs N E hdvd hX hQ hr hd hnd
  exact ⟨hconductor, fun ha => hE.2.1 (by simp [equation, ShortModel.scale, ha]),
    fun hb => hE.2.2 (by simp [equation, ShortModel.scale, hb]), hratio⟩

private theorem ratio_le_height (N : PrimitiveModel → ℕ) (E : ScaledModel)
    (hdvd : N E.1 ∣ E.1.val.equationDiscriminant.natAbs) :
    ratio N E ≤ 32 * E.equation.height := by
  have hN := conductor_pos N E.1 hdvd
  calc
    ratio N E ≤ ratio N E * N E.1 := Nat.le_mul_of_pos_right _ hN
    _ = 16 * E.equation.F.natAbs := ratio_mul N E hdvd
    _ ≤ 32 * E.equation.height := by
      rw [show (32 : ℕ) = 16 * 2 by decide, mul_assoc]
      exact Nat.mul_le_mul_left 16 E.equation.natAbs_F_le_twice_height

private def omittedSupport (N : PrimitiveModel → ℕ) (X Q : ℝ) : Finset ScaledModel :=
  (finite_scaledBox (X * Q)).toFinset.filter (fun E => omittedWeight N X Q E ≠ 0)

private theorem omittedSupport_card_le (N : PrimitiveModel → ℕ) {X Q δ M : ℝ}
    (hX : 0 < X) (hQ : 0 < Q) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hd : ∀ E, N E ∣ E.val.equationDiscriminant.natAbs)
    (ht : ∀ U Y : ℝ, 0 < U → 0 < Y → (regularRatioTail N U Y).Finite ∧
      ((regularRatioTail N U Y).ncard : ℝ) ≤ M * U ^ (5 / 6 + δ) / Y ^ (1 / 6 : ℝ)) :
    ((omittedSupport N X Q).card : ℝ) ≤
      M * X ^ (5 / 6 + δ) / (Q / 32) ^ (1 / 6 : ℝ) *
        (∑' n : ℕ, (n : ℝ) ^ (-6 : ℝ)) := by
  let S := omittedSupport N X Q
  let scale : ScaledModel → ℕ := fun E => E.2.val
  let factors := S.image scale
  let base := M * X ^ (5 / 6 + δ) / (Q / 32) ^ (1 / 6 : ℝ)
  have hbase : 0 ≤ base := by unfold base; positivity
  have hfiber (n : ℕ) (hn : n ∈ factors) :
      ((S.filter (fun E => scale E = n)).card : ℝ) ≤ base * (n : ℝ) ^ (-6 : ℝ) := by
    obtain ⟨E₀, _, hE₀⟩ := Finset.mem_image.mp hn
    have hn₀ : 0 < n := hE₀ ▸ E₀.2.property
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
    let U := X / (n : ℝ)^8
    let Y := Q / (32 * (n : ℝ)^4)
    obtain ⟨hfinite, hbound⟩ := ht U Y (by unfold U; positivity) (by unfold Y; positivity)
    let F := S.filter (fun E => scale E = n)
    have hmaps : Set.MapsTo Prod.fst (↑F : Set ScaledModel) (regularRatioTail N U Y) := by
      intro E hE
      obtain ⟨hmem, hscale⟩ := Finset.mem_filter.mp (show E ∈ F from hE)
      obtain ⟨hbox, hnz⟩ := Finset.mem_filter.mp (show E ∈ omittedSupport N X Q from hmem)
      have htE := omittedWeight_ne_zero_cutoffs N E hX (hd E.1)
        ((Set.Finite.mem_toFinset _).mp hbox) hnz
      change E.2.val = n at hscale
      simpa only [U, Y, hscale] using htE
    have hinj : Set.InjOn Prod.fst (↑F : Set ScaledModel) := by
      intro E hE G hG he
      exact Prod.ext he (Subtype.ext ((Finset.mem_filter.mp (show E ∈ F from hE)).2.trans
        (Finset.mem_filter.mp (show G ∈ F from hG)).2.symm))
    have hncard := Set.ncard_le_ncard_of_injOn Prod.fst hmaps hinj hfinite
    rw [Set.ncard_coe_finset] at hncard
    refine ((Nat.cast_le (α := ℝ)).mpr hncard).trans (hbound.trans ?_)
    have h32 : 0 < (Q / 32 : ℝ) := by positivity
    have hY : Y = (Q / 32) / (n : ℝ)^4 := by unfold Y; ring
    calc
      _ = base * (n : ℝ) ^ (-6 - 8 * δ) := by
        rw [hY, Real.div_rpow h32.le (by positivity)]
        unfold U base
        rw [Real.div_rpow hX.le (by positivity), ← Real.rpow_natCast_mul hnR.le,
          ← Real.rpow_natCast_mul hnR.le]
        norm_num
        rw [show (-6 - 8 * δ : ℝ) = 4 * (1 / 6) - 8 * (5 / 6 + δ) by ring,
          Real.rpow_sub hnR]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn₀) (by linarith)) hbase
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-6 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_image scale S, Nat.cast_sum]
  exact (Finset.sum_le_sum hfiber).trans (by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity)) hbase)

/-- Uniform truncation error inside the height box. The omitted contribution at scale
`s` is bounded using the ratio tail at conductor cutoff `X / s^8`. -/
theorem regularBox_mobius_error (N : PrimitiveModel → ℕ) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hd : ∀ E, N E ∣ E.val.equationDiscriminant.natAbs)
    (ht : ∀ U Y : ℝ, 0 < U → 0 < Y → (regularRatioTail N U Y).Finite ∧
      ((regularRatioTail N U Y).ncard : ℝ) ≤
        M * U ^ (5 / 6 + ε / 2) / Y ^ (1 / 6 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Q : ℝ, 1 ≤ X → 1 ≤ Q → Q ≤ X ^ (1 / 2 : ℝ) →
      |((regularBox N X (X * Q)).ncard : ℝ) - mobiusTruncatedSum N X Q| ≤
        C * X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ) := by
  obtain ⟨D, hD, hdiv⟩ := divisor_subpower (show 0 < ε / 6 by positivity)
  let K := D ^ 2 * (32 : ℝ) ^ (ε / 3)
  let L := ∑' n : ℕ, (n : ℝ) ^ (-6 : ℝ)
  refine ⟨K * M * (32 : ℝ) ^ (1 / 6 : ℝ) * L, by positivity, fun X Q hX hQ hQX => ?_⟩
  have hX₀ : 0 < X := by linarith
  have hQ₀ : 0 < Q := by linarith
  let S := omittedSupport N X Q
  have hpoint (E : ScaledModel) (hE : E ∈ S) : |omittedWeight N X Q E| ≤ K * X ^ (ε / 2) := by
    have hbox := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hE).1
    have hratio : (ratio N E : ℝ) ≤ 32 * (X * Q) :=
      (by exact_mod_cast ratio_le_height N E (hd E.1) : (ratio N E : ℝ) ≤
        32 * E.equation.height).trans (mul_le_mul_of_nonneg_left hbox.1 (by norm_num))
    have hratio₀ : ratio N E ≠ 0 :=
      (Nat.mul_pos (pow_pos E.2.property _) (discriminantRatio_pos N E.1 (hd E.1))).ne'
    have hdivE := hdiv _ hratio₀
    have hratio' : (ratio N E : ℝ) ≤ 32 * X ^ (3/2 : ℝ) := by
      apply hratio.trans
      rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hX₀, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQX hX₀.le) (by norm_num)
    refine (abs_omittedWeight_le N X Q E).trans ?_
    calc
      _ ≤ (D * (32 * X ^ (3/2 : ℝ)) ^ (ε / 6)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact hdivE.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio' (by positivity)) hD.le)
      _ = K * X ^ (ε / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX₀.le]
        unfold K
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 32),
          ← Real.rpow_mul_natCast hX₀.le]
        rw [show ε / 6 * (↑(2 : ℕ) : ℝ) = ε / 3 by push_cast; ring,
          show 3 / 2 * (ε / 6) * (↑(2 : ℕ) : ℝ) = ε / 2 by push_cast; ring]
        ring
  rw [regularBox_sub_mobiusTruncatedSum N X Q hd]
  change |∑ E ∈ (finite_scaledBox (X * Q)).toFinset, omittedWeight N X Q E| ≤ _
  rw [← Finset.sum_filter_of_ne (p := fun E => omittedWeight N X Q E ≠ 0)
    (fun _ _ => id)]
  change |∑ E ∈ S, omittedWeight N X Q E| ≤ _
  calc
    _ ≤ ∑ E ∈ S, |omittedWeight N X Q E| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _E ∈ S, K * X ^ (ε / 2) := Finset.sum_le_sum hpoint
    _ ≤ (M * X ^ (5 / 6 + ε / 2) / (Q / 32) ^ (1 / 6 : ℝ) * L) *
          (K * X ^ (ε / 2)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (omittedSupport_card_le N hX₀ hQ₀ (by positivity) hM hd ht) (by positivity)
    _ = _ := by
      have hpow : X ^ (5 / 6 + ε) = X ^ (5 / 6 + ε / 2) * X ^ (ε / 2) := by
        rw [← Real.rpow_add hX₀]
        congr 1
        ring
      rw [Real.div_rpow hQ₀.le (by norm_num), hpow]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

end Conductor
