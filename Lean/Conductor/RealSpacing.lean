module

public import Conductor.DiagonalReduction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The change of real coordinate in v2 §2, Lemma 2.1. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

def admissible (τ Y : ℝ) : Set ℚ :=
  {u | u ≠ 0 ∧ u ≠ 1 ∧ (ratRadical u : ℝ) ≤ Y * (ratHeight u : ℝ)^(1-2*τ)}

def chartSet (τ Y : ℝ) : Set ℚ := {u ∈ admissible τ Y | InChart u}

def alpha (n : ℕ) : ℝ := n / ((n : ℝ) - 2)

theorem one_le_alpha {n : ℕ} (hn : 3 ≤ n) : 1 ≤ alpha n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [alpha, le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
  linarith

theorem one_le_height_mul {u : ℚ} {M : ℝ} (hu : 0 < (u : ℝ)) (hm : (u : ℝ) ≤ M) :
    1 ≤ (ratHeight u : ℝ) * M := by
  have hp := Rat.num_pos.mpr (Rat.cast_pos.mp hu)
  have hd : (0:ℝ) < u.den := by exact_mod_cast Nat.pos_of_ne_zero u.den_nz
  calc
    1 ≤ (u.num : ℝ) := by exact_mod_cast (show 1 ≤ u.num by omega)
    _ = (u.den : ℝ) * u := by rw [Rat.cast_def, mul_div_cancel₀ _ hd.ne']
    _ ≤ _ := mul_le_mul (by exact_mod_cast (le_max_right u.num.natAbs u.den)) hm
      hu.le (Nat.cast_nonneg _)

theorem log_weight_le {τ Y M : ℝ} (hτ : 0 < τ) (hY : 0 < Y)
    {u : ℚ} (hu : u ∈ chartSet τ Y) (hm : (u : ℝ) ≤ M) :
    Real.log (ratRadical u) - (1-τ)*Real.log (ratHeight u) ≤ Real.log Y + τ*Real.log M := by
  have hU : (0 : ℝ) < ratHeight u := by exact_mod_cast ratHeight_pos u
  have hR : (0 : ℝ) < ratRadical u := by exact_mod_cast ratRadical_pos u
  have hM := hu.2.1.trans_le hm
  have h1 := Real.log_nonneg (one_le_height_mul hu.2.1 hm)
  rw [Real.log_mul hU.ne' hM.ne'] at h1
  have h2 := Real.log_le_log hR hu.1.2.2
  rw [Real.log_mul hY.ne' (Real.rpow_pos_of_pos hU _).ne', Real.log_rpow hU] at h2
  linarith [mul_nonneg hτ.le h1]

theorem concave_gap {m M τ : ℝ} (hm : 0 < m) (hM : 0 < M) (hτ : 0 < τ) (ht : τ ≤ 1) :
    τ * M^τ * (1 - m/M) ≤ M^τ - m^τ := by
  have hp : 0 < M^τ := Real.rpow_pos_of_pos hM _
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ m/M - 1 by linarith [div_pos hm hM]) hτ.le ht
  rw [show 1 + (m / M - 1) = m/M by ring, Real.div_rpow hm.le hM.le] at h
  have hh := (div_le_iff₀ hp).mp h
  linarith

/-- Multiplying by the bin scale avoids small denominators in the packing step. -/
theorem rescaled_gap {m M α τ Y B : ℝ} (hm : 0 < m) (hlt : m < M) (hM : M ≤ 1)
    (hα : 1 ≤ α) (hτ : 0 < τ) (ht : τ ≤ 1) (hY : 0 < Y)
    (hg : -Real.log (1 - m/M) ≤ α * (Real.log Y + τ * Real.log M) + B) :
    1 ≤ (Real.exp B / τ * Y ^ α) * (M^τ - m^τ) := by
  have hp := hm.trans hlt
  have hd : 0 < 1 - m/M := sub_pos.mpr ((div_lt_one hp).mpr hlt)
  have hscale : 1 ≤ Real.exp B * Y^α * M^τ * (1-m/M) := by
    rw [← Real.log_nonneg_iff (by positivity)]
    rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hY,
      Real.log_rpow hp]
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hα) hτ.le) (Real.log_nonpos hp.le hM)
    linarith only [hneg,hg]
  refine le_trans hscale ?_
  calc
    _ = (Real.exp B / τ * Y ^ α) * (τ * M^τ * (1-m/M)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (concave_gap hm hp hτ ht) (by positivity)

variable {n : ℕ} [NeZero n]

/-- Both the polynomial and the constant are fixed before Y is chosen. -/
theorem separation_of_diagonalBound {τ : ℝ} (hn : 3 ≤ n) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hd : DiagonalBound n τ) :
    ∃ (f : MvPolynomial (Fin n) ℚ) (K : ℝ), f ≠ 0 ∧ 0 < K ∧
      ∀ Y : ℝ, 1 ≤ Y → ∀ x : Fin n → ℚ, (∀ i, x i ∈ chartSet τ Y) →
        eval x f ≠ 0 → ∃ a b, 1 ≤ (K * Y ^ alpha n) * ((x b : ℝ)^τ - (x a : ℝ)^τ) := by
  obtain ⟨f,C,hf,hd⟩ := hd
  let B := C / ((n : ℝ) - 2) + Real.log 2
  refine ⟨f,Real.exp B / τ,hf,by positivity,?_⟩
  intro Y hY x hx he
  have hY' := zero_lt_one.trans_le hY
  obtain ⟨⟨i,j,hij⟩,hu⟩ := hd x (fun i => ⟨(hx i).1.1,(hx i).1.2.1⟩) he
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun i => (x i : ℝ)) Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ (fun i => (x i : ℝ)) Finset.univ_nonempty
  have hmin (k : Fin n) : (x a : ℝ) ≤ x k := ha k (Finset.mem_univ _)
  have hmax (k : Fin n) : (x k : ℝ) ≤ x b := hb k (Finset.mem_univ _)
  have hab : (x a : ℝ) < x b := by
    by_contra! h
    exact hij (Rat.cast_injective (α := ℝ) (by linarith [hmin i,hmin j,hmax i,hmax j]))
  refine ⟨a,b,rescaled_gap (hx a).2.1 hab ((hx b).2.2.trans (by norm_num))
    (one_le_alpha hn) hτ ht hY' ?_⟩
  have hl := exceptionalHeight_lower (fun i => (hx i).2) a b hmin hmax hab
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_weight_le hτ hY' (hx i) (hmax i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hp : 0 < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hupper : exceptionalHeight x ≤
      ((n : ℝ) * (Real.log Y + τ * Real.log (x b)) + C) / ((n : ℝ) - 2) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact hu.trans (add_le_add hs le_rfl)
  rw [add_div, mul_div_right_comm] at hupper
  unfold alpha B
  linarith only [hl, hupper]

end Conductor.Diagonal
