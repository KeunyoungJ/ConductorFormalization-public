module

public import Conductor.Counting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.NormNum

@[expose] public section

open Filter

namespace Conductor.PrimitiveModel

variable (N : PrimitiveModel → ℕ)

/-- The height moment in the English v2 Proposition 3.1, extended by zero
on the models with `j = 0` or `j = 1728`. -/
noncomputable def regularWeight (s : ℝ) (E : PrimitiveModel) : ℝ :=
  if E.val.A ≠ 0 ∧ E.val.B ≠ 0 then
    (E.val.height : ℝ) ^ (1 / 6 : ℝ) / (N E : ℝ) ^ s
  else 0

/-- Models with both coefficients nonzero, conductor below `X`, and height
strictly greater than `Z`. -/
def regularTail (X Z : ℝ) : Set PrimitiveModel :=
  {E ∈ below N X | Z < (E.val.height : ℝ) ∧ E.val.A ≠ 0 ∧ E.val.B ≠ 0}

/-- The two axes are counted separately in §3, with no height restriction. -/
def exceptional (X : ℝ) : Set PrimitiveModel :=
  {E ∈ below N X | E.val.A = 0 ∨ E.val.B = 0}

/-- A positive lower bound for the weight on a set gives finiteness and bounds
its cardinality by the total moment divided by that lower bound. -/
theorem regularWeight_finite_and_ncard_mul_le {s threshold : ℝ} {T : Set PrimitiveModel}
    (hMoment : Summable (regularWeight N s)) (hThreshold : 0 < threshold)
    (hTerm : ∀ E ∈ T, threshold ≤ regularWeight N s E) :
    T.Finite ∧ (T.ncard : ℝ) * threshold ≤ ∑' E, regularWeight N s E := by
  have hFinite : T.Finite := by
    have hSmall : ∀ᶠ E in cofinite, regularWeight N s E < threshold :=
      hMoment.tendsto_cofinite_zero.eventually_lt_const hThreshold
    exact (eventually_cofinite.mp hSmall).subset fun E hE => not_lt.mpr (hTerm E hE)
  refine ⟨hFinite, ?_⟩
  calc
    _ = ∑ _E ∈ hFinite.toFinset, threshold := by
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hFinite]
    _ ≤ ∑ E ∈ hFinite.toFinset, regularWeight N s E :=
      Finset.sum_le_sum fun E hE => hTerm E (hFinite.mem_toFinset.mp hE)
    _ ≤ ∑' E, regularWeight N s E := by
      apply hMoment.sum_le_tsum
      intro E _
      unfold regularWeight
      split_ifs
      · exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact le_rfl

/-- Summability of the height moment makes the nonexceptional height tail
finite and gives the first term of the bound in v2 (9). -/
theorem regularTail_finite_and_ncard_le {s X Z : ℝ}
    (hN : ∀ E, 0 < N E) (hs : 0 < s) (hMoment : Summable (regularWeight N s))
    (hX : 0 < X) (hZ : 0 < Z) :
    (regularTail N X Z).Finite ∧
      ((regularTail N X Z).ncard : ℝ) ≤
        (∑' E, regularWeight N s E) * X ^ s / Z ^ (1 / 6 : ℝ) := by
  let threshold : ℝ := Z ^ (1 / 6 : ℝ) / X ^ s
  have hThreshold : 0 < threshold :=
    div_pos (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hX _)
  have hTerm {E : PrimitiveModel} (hE : E ∈ regularTail N X Z) :
      threshold ≤ regularWeight N s E := by
    obtain ⟨hBelow, hHeight, hA, hB⟩ := hE
    have hConductor : (N E : ℝ) < X := hBelow
    have hPos : 0 < (N E : ℝ) := by exact_mod_cast hN E
    have hHeightPower : Z ^ (1 / 6 : ℝ) ≤ (E.val.height : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hZ.le hHeight.le (by norm_num)
    have hConductorPower : (N E : ℝ) ^ s ≤ X ^ s :=
      Real.rpow_le_rpow hPos.le hConductor.le hs.le
    rw [regularWeight, ite_eq_left ⟨hA, hB⟩]
    exact div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hHeightPower
      (Real.rpow_pos_of_pos hPos _) hConductorPower
  obtain ⟨hFinite, hCard⟩ := regularWeight_finite_and_ncard_mul_le N hMoment hThreshold
    (fun _ hE => hTerm hE)
  refine ⟨hFinite, ?_⟩
  rw [← div_div_eq_mul_div]
  exact (le_div_iff₀ hThreshold).mpr hCard

/-- Applying the moment at Z = X^(9/8) and adding the two axes gives (9). -/
theorem high_finite_and_ncard_le {s X : ℝ}
    (hN : ∀ E, 0 < N E) (hs : 0 < s) (hMoment : Summable (regularWeight N s))
    (hX : 0 < X) (hAxes : (exceptional N X).Finite) :
    (high N X).Finite ∧ ((high N X).ncard : ℝ) ≤
      (∑' E, regularWeight N s E) * X ^ (s - 3 / 16) + (exceptional N X).ncard := by
  let Z := X ^ (9 / 8 : ℝ)
  obtain ⟨hFinite, hCard⟩ := regularTail_finite_and_ncard_le N hN hs hMoment
    hX (show 0 < Z from Real.rpow_pos_of_pos hX _)
  have hCover : high N X ⊆ regularTail N X Z ∪ exceptional N X := by
    intro E hE
    by_cases ha : E.val.A = 0
    · exact Or.inr ⟨hE.1, Or.inl ha⟩
    by_cases hb : E.val.B = 0
    · exact Or.inr ⟨hE.1, Or.inr hb⟩
    exact Or.inl ⟨hE.1, lt_of_not_ge hE.2, ha, hb⟩
  have hUnion := hFinite.union hAxes
  refine ⟨hUnion.subset hCover, ?_⟩
  have hCount := (Set.ncard_le_ncard hCover hUnion).trans (Set.ncard_union_le _ _)
  have hCast := Nat.cast_le (α := ℝ) |>.mpr hCount
  rw [Nat.cast_add] at hCast
  refine hCast.trans (add_le_add ?_ le_rfl)
  rw [Real.rpow_sub hX, ← mul_div_assoc]
  unfold Z at hCard
  rw [← Real.rpow_mul hX.le, show (9 / 8 : ℝ) * (1 / 6) = 3 / 16 by norm_num] at hCard
  exact hCard

end Conductor.PrimitiveModel
