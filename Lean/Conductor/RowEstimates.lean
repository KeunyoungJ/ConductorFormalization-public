module

public import Conductor.MobiusTruncation
public import Conductor.RowDiscrepancy
public import Conductor.RowMass
public import Conductor.RowCRT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Asymptotics.Defs

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical

namespace Conductor

/-- The row data required by the geometric counting estimate. This is the
arithmetic content of the manuscript's lem:rows (1), with the mass specified. -/
def RowCongruences (h : ArithmeticInputs) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ r d : ℕ, 0 < r → d ∣ r → Squarefree (r/d) →
    ∃ M L : ℕ, M ≤ C*r ∧ L ≤ C*r^2 ∧ PeriodicRows M L
      (fun E => r ∣ ScaledModel.ratio (conductor h ∘ PrimitiveModel.classOf) E ∧
        divisorPrimitive E.equation d) (rowMass h r d)

private theorem rowCount_eq_lattice (h : ArithmeticInputs) {X Q : ℝ} {r d L : ℕ}
    (T : ℤ → Finset (ZMod L))
    (hT : ∀ E : ScaledModel, (E.equation.B : ZMod L) ∈ T E.equation.A ↔
      r ∣ ScaledModel.ratio (conductor h ∘ PrimitiveModel.classOf) E ∧ divisorPrimitive E.equation d) :
    rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d =
      {z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ offAxisBox (X * Q) (d * X / 16) ∧
        (z.2 : ZMod L) ∈ T z.1}.ncard := by
  let D := (finite_scaledBox (X * Q)).toFinset.filter fun E =>
    r ∣ ScaledModel.ratio (conductor h ∘ PrimitiveModel.classOf) E ∧
    divisorPrimitive E.equation d ∧ (16 : ℝ) * E.equation.F.natAbs < (d : ℝ) * X
  have hmem (E : ScaledModel) : E ∈ D ↔
      ((E.equation.A : ℝ), (E.equation.B : ℝ)) ∈ offAxisBox (X*Q) (d * X / 16) ∧
        (E.equation.B : ZMod L) ∈ T E.equation.A := by
    have hF : 0 < (E.equation.F.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr E.equation_nonsingular
    have hcut : (E.equation.F.natAbs : ℝ) < (d : ℝ) * X / 16 ↔
        16 * (E.equation.F.natAbs : ℝ) < (d : ℝ) * X := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16), mul_comm]
    simp only [D, Finset.mem_filter, Set.Finite.mem_toFinset, offAxisBox, Set.mem_ofPred_eq,
      coeff_mem_realBox, scaledBox, hT, hF, true_and, hcut, Int.cast_ne_zero]
    tauto
  change D.card = _
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun E _ => (E.equation.A,E.equation.B))
  · intro E he
    exact (hmem E).mp he
  · intro E G _ _ he
    apply ScaledModel.equivEquation.injective
    apply Subtype.ext
    exact congrArg₂ ShortModel.mk (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro z hz
    let W : ShortModel := ⟨z.1,z.2⟩
    have hF : W.IsNonsingular := by
      have hbox := ((coeff_mem_realBox (Z := X*Q) (Y := (d : ℝ) * X / 16) W).mp hz.1.1).2.1
      exact Int.natAbs_pos.mp (by exact_mod_cast hbox)
    let E := ScaledModel.equivEquation.symm ⟨W,hF⟩
    have he : E.equation = W := congrArg Subtype.val (ScaledModel.equivEquation.apply_symm_apply ⟨W,hF⟩)
    refine ⟨E, (hmem E).mpr ?_, ?_⟩
    · rw [he]
      exact hz
    · rw [he]

/-- Uniform estimate eq:lattice-count, derived from the specified row congruences. -/
theorem row_count_error (h : ArithmeticInputs) (hc : RowCongruences h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X Q : ℝ) (r d : ℕ), 1 ≤ X → 1 ≤ Q → Q ≤ X ^ (1 / 2 : ℝ) →
      0 < r → (r : ℝ) ≤ Q → d ∣ r → Squarefree (r/d) →
      |(rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d : ℝ) -
        rowMass h r d * (realVolume * mainScale (d * X / 16))| ≤
        D * rowMass h r d *
          (d * X * (X * Q)^(-1 / 6 : ℝ) + r * √(X * Q) + (r : ℝ)^2 * (X * Q)^(1/3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := hc
  let c := (C : ℝ)
  let J := 2 * (8 : ℝ) ^ (1 / 6 : ℝ)
  refine ⟨32 * c * (1+c) + 32*c + J, by positivity, fun X Q r d hX hQ hQX hr hrQ hd hsf => ?_⟩
  obtain ⟨M, L, hCM, hCL, hrow⟩ := hc r d hr hd hsf
  obtain ⟨hM, hL, T, w, hw, hT, he, hm⟩ := hrow
  let : NeZero M := hM
  let : NeZero L := hL
  let Z := X * Q
  let Y := (d : ℝ) * X / 16
  let ρ := rowMass h r d
  have hρ : 0 ≤ ρ := rowMass_nonneg h r d
  have hd₀ := Nat.pos_of_dvd_of_pos hd hr
  have hX₀ := zero_lt_one.trans_le hX
  have hQ₀ := zero_lt_one.trans_le hQ
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hX hQ
  have hY : 0 < Y := by unfold Y; positivity
  have hdQ : (d : ℝ) ≤ Q := (by exact_mod_cast Nat.le_of_dvd hr hd : (d : ℝ) ≤ r).trans hrQ
  have hYZ : 16 * Y ≤ Z := by
    unfold Y Z
    nlinarith [mul_le_mul_of_nonneg_right hdQ hX₀.le]
  have ha := realBox_row_discrepancy (Y := Y) hZ T w hw hT
  dsimp only at ha
  change |(_ : ℝ) - _| ≤ _ at ha
  dsimp only [Z, Y] at ha
  rw [← rowCount_eq_lattice h T he, hm] at ha
  have hb := realBox_volume_error hY hYZ
  have hrZ : (r : ℝ) ≤ Z ^ (1 / 3 : ℝ) := by
    have hQ2 : Q ^ 2 ≤ X := by
      have h := pow_le_pow_left₀ hQ₀.le hQX 2
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hX₀.le] at h
      exact h
    have hQ3 : Q ^ 3 ≤ Z := by unfold Z; rw [pow_succ]; exact mul_le_mul_of_nonneg_right hQ2 hQ₀.le
    apply hrQ.trans
    apply (pow_le_pow_iff_left₀ hQ₀.le (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rwa [show (Z ^ (1/3 : ℝ))^3 = Z by
      simpa [one_div] using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ Z) (by decide : (3 : ℕ) ≠ 0)]
  have hvol : |ρ * volume.real (realBox Z Y) - ρ * (realVolume * mainScale Y)| ≤
      ρ * (J * Y * Z ^ (-1 / 6 : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hρ]
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hb.1)), neg_sub]
    exact mul_le_mul_of_nonneg_left hb.2 hρ
  have hgeom : (8 : ℝ) *
      (2 * (c * (r : ℝ)^2) * ρ * (2 * Z^(1/3 : ℝ) + 2 * (c * r)) + 4 * √Z * (c * r) * ρ) ≤
      (32 * c * (1+c)) * ρ * ((r : ℝ)^2 * Z^(1/3 : ℝ)) + (32*c) * ρ * (r * √Z) := by
    nlinarith only [mul_le_mul_of_nonneg_left hrZ (by positivity :
      0 ≤ 32 * c^2 * (r : ℝ)^2 * ρ)]
  let count : ℝ := rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d
  have hMc : (M : ℝ) ≤ c * r := by unfold c; exact_mod_cast hCM
  have hLc : (L : ℝ) ≤ c * (r : ℝ)^2 := by unfold c; exact_mod_cast hCL
  have hmono : (8 : ℝ) * (2 * L * ρ * (2 * Z^(1/3 : ℝ) + 2 * M) + 4 * √Z * M * ρ) ≤
      8 * (2 * (c * (r : ℝ)^2) * ρ * (2 * Z^(1/3 : ℝ) + 2 * (c * r)) +
        4 * √Z * (c * r) * ρ) := by gcongr
  have hin := ha.trans (hmono.trans hgeom)
  change |count - ρ * (realVolume * mainScale Y)| ≤ _
  rw [show count - ρ * (realVolume * mainScale Y) =
    (count - ρ * volume.real (realBox Z Y)) + (ρ * volume.real (realBox Z Y) -
      ρ * (realVolume * mainScale Y)) by ring]
  refine (abs_add_le ..).trans ((add_le_add hin hvol).trans ?_)
  have hY' : Y ≤ (d : ℝ) * X := by
    unfold Y
    exact div_le_self (by positivity) (by norm_num)
  have hJ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hY' (Real.rpow_nonneg (by positivity : 0 ≤ Z) (-1/6 : ℝ)))
    (by positivity : 0 ≤ J)) hρ
  have h1 : 0 ≤ ρ * ((r : ℝ)^2 * Z^(1/3 : ℝ)) := by positivity
  have h2 : 0 ≤ ρ * (r * √Z) := by positivity
  have h3 : 0 ≤ ρ * (d * X * Z^(-1/6 : ℝ)) := by positivity
  change _ ≤ (32 * c * (1+c) + 32*c + J) * ρ *
    (d * X * Z^(-1/6 : ℝ) + r * √Z + (r : ℝ)^2 * Z^(1/3 : ℝ))
  nlinarith only [hJ, mul_nonneg h1 (by positivity : 0 ≤ 32*c + J),
    mul_nonneg h2 (by positivity : 0 ≤ 32 * c * (1+c) + J),
    mul_nonneg h3 (by positivity : 0 ≤ 32 * c * (1+c) + 32*c)]

private theorem mem_rowDivisors {r d : ℕ} : d ∈ rowDivisors r ↔ d ∈ r.divisors ∧ Squarefree (r/d) := by
  simp [rowDivisors]

private def rowWeight (h : ArithmeticInputs) (r : ℕ) : ℝ :=
  ∑ d ∈ rowDivisors r, rowMass h r d

private theorem rowWeight_nonneg (h : ArithmeticInputs) (r : ℕ) : 0 ≤ rowWeight h r :=
  Finset.sum_nonneg (fun _ _ => rowMass_nonneg h ..)

def rowCoefficient (h : ArithmeticInputs) (r : ℕ) : ℝ :=
  ∑ d ∈ rowDivisors r, (ArithmeticFunction.moebius (r / d) : ℝ) *
    mainScale (d : ℝ) * rowMass h r d

private theorem abs_rowCoefficient_le (h : ArithmeticInputs) (r : ℕ) :
    |rowCoefficient h r| ≤ (r : ℝ) ^ (5/6 : ℝ) * rowWeight h r := by
  unfold rowCoefficient rowWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hdiv, hr⟩ := Nat.mem_divisors.mp (mem_rowDivisors.mp hd).1
  have hle : mainScale (d : ℝ) ≤ mainScale (r : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hdiv)
      (by norm_num)
  have hμ : |(ArithmeticFunction.moebius (r / d) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
  have hpos : 0 ≤ mainScale (d : ℝ) := by unfold mainScale; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (rowMass_nonneg h ..), abs_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_right ?_ (rowMass_nonneg h ..)
  exact (mul_le_mul_of_nonneg_right hμ hpos).trans (by simpa [mainScale] using hle)

private theorem rowCoefficient_tail_bound (h : ArithmeticInputs) {σ Q : ℝ}
    (hσ : 5/6 < σ) (hQ : 1 ≤ Q)
    (hSum : Summable (fun r : ℕ => (r : ℝ)^σ * rowWeight h r)) :
    |(∑' r, rowCoefficient h r) - ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, rowCoefficient h r| ≤
      Q ^ (5/6 - σ) * ∑' r : ℕ, (r : ℝ)^σ * rowWeight h r := by
  let D := Finset.Icc 1 ⌊Q⌋₊
  let g (r : ℕ) := (r : ℝ)^σ * rowWeight h r
  have hg (r : ℕ) : 0 ≤ g r := mul_nonneg (by positivity) (rowWeight_nonneg h _)
  have hnorm : Summable (fun r => ‖rowCoefficient h r‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hSum
    rw [Real.norm_eq_abs]
    apply (abs_rowCoefficient_le h r).trans
    by_cases hr : r = 0
    · simp [hr, Real.zero_rpow (show σ ≠ 0 by linarith)]
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.pos_of_ne_zero hr) hσ.le) (rowWeight_nonneg h _)
  change |(∑' r, rowCoefficient h r) - ∑ r ∈ D, rowCoefficient h r| ≤ _
  rw [← hnorm.of_norm.sum_add_tsum_compl (s := D), add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hnorm.subtype _)).trans ?_
  have hle (r : ↥((↑D : Set ℕ)ᶜ)) : ‖rowCoefficient h r‖ ≤ Q ^ (5/6 - σ) * g r := by
    rw [Real.norm_eq_abs]
    apply (abs_rowCoefficient_le h r).trans
    by_cases hr : r.val = 0
    · simp [hr, g, Real.zero_rpow (show σ ≠ 0 by linarith)]
    · have hqr : Q ≤ (r.val : ℝ) := by
        by_contra! hh
        exact r.property (Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hr, Nat.le_floor hh.le⟩)
      have hpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hQ) hqr
        (show 5/6 - σ ≤ 0 by linarith)
      have hpos : 0 < (r.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      have he : (r.val : ℝ) ^ (5/6 : ℝ) = (r.val : ℝ) ^ (5/6 - σ) * (r.val : ℝ)^σ := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (hg r)
  calc
    _ ≤ ∑' r : ↥((↑D : Set ℕ)ᶜ), Q ^ (5/6 - σ) * g r :=
      (hnorm.subtype _).tsum_le_tsum hle ((hSum.subtype _).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (Summable.tsum_subtype_le g ((↑D : Set ℕ)ᶜ) hg hSum) (by positivity)

private theorem sum_rowWeight_le (h : ArithmeticInputs) {σ Q : ℝ}
    (hσ : σ < 1) (hQ : 1 ≤ Q)
    (hSum : Summable (fun r : ℕ => (r : ℝ)^σ * rowWeight h r)) :
    ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, (r : ℝ) * rowWeight h r ≤
      Q ^ (1-σ) * ∑' r : ℕ, (r : ℝ)^σ * rowWeight h r := by
  let g (r : ℕ) := (r : ℝ)^σ * rowWeight h r
  have hg (r : ℕ) : 0 ≤ g r := mul_nonneg (by positivity) (rowWeight_nonneg h _)
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, Q^(1-σ) * g r := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_Icc.mp hr
      have hpos : 0 < (r : ℝ) := by exact_mod_cast hr'.1
      have hle : (r : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp hr'.2
      have he : (r : ℝ) = (r : ℝ) ^ (1-σ) * (r : ℝ)^σ := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      nth_rw 1 [he]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle (by linarith)) (hg r)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                                  (hSum.sum_le_tsum _ (fun _ _ => hg _)) (by positivity)

/-- The fixed leading coefficient obtained by summing the signed row masses. -/
def rowMainConstant (h : ArithmeticInputs) : ℝ :=
  realVolume * mainScale (1 / 16) * ∑' r : ℕ, rowCoefficient h r

set_option maxHeartbeats 1000000 in
open Filter Asymptotics in
/-- The asymptotic of the truncated sum with Q = X^(1/3). This uses the
uniform residue description to apply the geometric estimate to each row. -/
theorem mobiusTruncatedSum_isBigO_of_rowCongruences (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p) (hc : RowCongruences h)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℝ => mobiusTruncatedSum (conductor h ∘ PrimitiveModel.classOf) X
      (X ^ (1 / 3 : ℝ)) - rowMainConstant h * mainScale X) =O[atTop]
      fun X => X ^ (7 / 9 + ε) := by
  let δ := min ε (1/12 : ℝ)
  let σ := 1-δ
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hσ : 5/6 < σ := by
    have hd := min_le_right ε (1/12 : ℝ)
    unfold σ
    linarith
  have hσ₁ : σ < 1 := by unfold σ; linarith
  let g (r : ℕ) := (r : ℝ)^σ * rowWeight h r
  have hg : Summable g := by
    simpa only [g, rowWeight] using
      (summable_weighted_rowMass h hs (σ := σ) (by linarith) hσ₁)
  let M := ∑' r, g r
  have hM : 0 ≤ M := tsum_nonneg (fun r => mul_nonneg (by positivity) (rowWeight_nonneg h r))
  let A := realVolume * mainScale (1/16)
  have hA : 0 ≤ A := mul_nonneg realVolume_pos.le (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨D, hD, herr⟩ := row_count_error h hc
  refine Asymptotics.isBigO_iff.mpr ⟨3*D*M+A*M, (eventually_ge_atTop (1 : ℝ)).mono fun X hX => ?_⟩
  let Q := X ^ (1/3 : ℝ)
  let Z := X * Q
  let R := Finset.Icc 1 ⌊Q⌋₊
  let S := mobiusTruncatedSum (conductor h ∘ PrimitiveModel.classOf) X Q
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hQ : 1 ≤ Q := Real.one_le_rpow hX (by norm_num)
  have hQX : Q ≤ X ^ (1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hZX : Z = X ^ (4/3 : ℝ) := by
    dsimp [Z, Q]
    calc
      _ = X^((1 : ℝ) + 1/3) := by rw [Real.rpow_add hX₀, Real.rpow_one]
      _ = _ := by norm_num
  have hScale (d : ℕ) : realVolume * mainScale (d * X / 16) =
      A * mainScale X * mainScale (d : ℝ) := by
    unfold A mainScale
    rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (Nat.cast_nonneg _) hX₀.le,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    ring
  have hpoint (r d : ℕ) (hr : r ∈ R) (hd : d ∈ rowDivisors r) :
      |(rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d : ℝ) -
          rowMass h r d * (A * mainScale X * mainScale (d : ℝ))| ≤
        (3 * D * X ^ (7/9 : ℝ)) * ((r : ℝ) * rowMass h r d) := by
    have hrpos := (Finset.mem_Icc.mp hr).1
    have hrQ := (Nat.le_floor_iff hQ₀.le).mp (Finset.mem_Icc.mp hr).2
    obtain ⟨hdiv, hsf⟩ := mem_rowDivisors.mp hd
    have hdvd := (Nat.mem_divisors.mp hdiv).1
    have hle : (d : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hrpos hdvd
    have hεr := herr X Q r d hX hQ hQX hrpos hrQ hdvd hsf
    rw [hScale] at hεr
    refine hεr.trans ?_
    have hpow₁ : X * Z^(-1/6 : ℝ) = X^(7/9 : ℝ) := by
      rw [hZX, ← Real.rpow_mul hX₀.le]
      calc
        _ = X^(1 + 4/3 * (-1/6) : ℝ) := by rw [Real.rpow_add hX₀, Real.rpow_one]
        _ = _ := by norm_num
    have hpow₂ : √Z ≤ X^(7/9 : ℝ) := by
      rw [Real.sqrt_eq_rpow, hZX, ← Real.rpow_mul hX₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hpow₃ : Q * Z^(1/3 : ℝ) = X^(7/9 : ℝ) := by
      rw [hZX, ← Real.rpow_mul hX₀.le]
      unfold Q
      rw [← Real.rpow_add hX₀]
      norm_num
    have hsum : (d : ℝ) * X * Z^(-1/6 : ℝ) + (r : ℝ) * √Z +
        (r : ℝ)^2 * Z^(1/3 : ℝ) ≤ 3 * (r : ℝ) * X^(7/9 : ℝ) := by
      calc
        _ ≤ (r : ℝ) * (X * Z^(-1/6 : ℝ)) + (r : ℝ) * √Z +
            (r : ℝ) * (Q * Z^(1/3 : ℝ)) := by
              nlinarith only [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ X*Z^(-1/6 : ℝ)),
                mul_le_mul_of_nonneg_right hrQ (by positivity : 0 ≤ (r : ℝ)*Z^(1/3 : ℝ))]
        _ ≤ _ := by rw [hpow₁, hpow₃]; linarith [mul_le_mul_of_nonneg_left hpow₂ (Nat.cast_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hD (rowMass_nonneg h ..))).trans_eq (by ring)
  have hS : S = ∑ r ∈ R, ∑ d ∈ rowDivisors r,
      (ArithmeticFunction.moebius (r/d) : ℝ) * rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d := by
    rw [show S = _ from mobiusTruncatedSum_eq_sum_rowCount _ X Q hQ₀.le (conductor_dvd h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold rowDivisors
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hh : Squarefree (r/d)
    · simp [hh]
    · simp [hh, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh]
  have hpart : |S - (A * mainScale X) * ∑ r ∈ R, rowCoefficient h r| ≤
      (3 * D * X ^ (7/9 : ℝ)) * (Q^(1-σ) * M) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ R, (3 * D * X ^ (7/9 : ℝ)) * ((r : ℝ) * rowWeight h r) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [rowCoefficient, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [rowWeight, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro d hd
        let μ := (ArithmeticFunction.moebius (r/d) : ℝ)
        have hμ : |μ| ≤ 1 := by
          dsimp [μ]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r/d)
        change |μ * rowCount _ X Q r d - A * mainScale X *
          (μ * mainScale (d : ℝ) * rowMass h r d)| ≤ _
        rw [show μ * rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d -
            A * mainScale X * (μ * mainScale (d : ℝ) * rowMass h r d) =
            μ * ((rowCount (conductor h ∘ PrimitiveModel.classOf) X Q r d : ℝ) -
              rowMass h r d * (A * mainScale X * mainScale (d : ℝ))) by ring, abs_mul]
        exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans (by simpa [mul_assoc] using hpoint r d hr hd)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_rowWeight_le h hσ₁ hQ hg) (by positivity)
  have htail := rowCoefficient_tail_bound h hσ hQ hg
  have hsplit : |S - rowMainConstant h * mainScale X| ≤
      (3 * D * X ^ (7/9 : ℝ)) * (Q^(1-σ) * M) +
        (A * mainScale X) * (Q^(5/6-σ) * M) := by
    let U := ∑ r ∈ R, rowCoefficient h r
    let V := ∑' r, rowCoefficient h r
    have he : S - rowMainConstant h * mainScale X =
        (S - (A * mainScale X) * U) - (A * mainScale X) * (V-U) := by
      unfold rowMainConstant U V A
      ring
    rw [he]
    refine (abs_sub _ _).trans (add_le_add hpart ?_)
    have hprod : 0 ≤ A * mainScale X := mul_nonneg hA (Real.rpow_nonneg hX₀.le _)
    rw [abs_mul, abs_of_nonneg hprod]
    exact mul_le_mul_of_nonneg_left htail hprod
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX₀.le _)]
  change |S - rowMainConstant h * mainScale X| ≤ _
  refine hsplit.trans ?_
  have hα : X ^ (7/9 : ℝ) * Q^(1-σ) ≤ X^(7/9+ε) := by
    unfold Q
    rw [← Real.rpow_mul hX₀.le, ← Real.rpow_add hX₀]
    exact Real.rpow_le_rpow_of_exponent_le hX (by unfold σ; linarith)
  have hβ : mainScale X * Q^(5/6-σ) ≤ X^(7/9+ε) := by
    unfold Q mainScale
    rw [← Real.rpow_mul hX₀.le, ← Real.rpow_add hX₀]
    exact Real.rpow_le_rpow_of_exponent_le hX (by unfold σ; linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ 3 * D * M),
    mul_le_mul_of_nonneg_left hβ (mul_nonneg hA hM)]

end Conductor
