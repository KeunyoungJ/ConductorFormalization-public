module

public import Conductor.RealSpacing
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Packing on the real chart and interpolation off the exceptional locus
in v2, Lemma 2.1. In particular, finiteness is proved before using ncard. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

theorem grid_card_le {n : ℕ} {f : MvPolynomial (Fin n) ℚ} (hf : f ≠ 0)
    (S : Finset ℚ) (hs : ∀ x : Fin n → ℚ, (∀ i, x i ∈ S) → eval x f = 0) :
    S.card ≤ f.totalDegree := by
  by_contra! h
  exact hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ => S)
    (fun i => (degreeOf_le_totalDegree f i).trans_lt h) hs)

private theorem same_bin {s t : ℝ} (hs : 0 ≤ s) (h : ⌊s⌋₊ = ⌊t⌋₊) :
    t - s < 1 := by
  have hh := Nat.floor_le hs
  rw [h] at hh
  linarith [Nat.lt_floor_add_one t]

theorem packed_card_le {n : ℕ} {f : MvPolynomial (Fin n) ℚ} (hf : f ≠ 0)
    {S : Set ℚ} {L : ℝ} (hL : 0 ≤ L) {w : ℚ → ℝ}
    (hw : ∀ u ∈ S, 0 ≤ w u ∧ w u ≤ 1)
    (hsep : ∀ x : Fin n → ℚ, (∀ i, x i ∈ S) → eval x f ≠ 0 →
      ∃ a b, 1 ≤ L * (w (x b) - w (x a))) :
    S.Finite ∧ S.ncard ≤ f.totalDegree * (⌊L⌋₊ + 1) := by
  let bin (u : ℚ) := ⌊L * w u⌋₊
  have hbound (s : Finset ℚ) (hs : (s : Set ℚ) ⊆ S) :
      s.card ≤ f.totalDegree * (⌊L⌋₊ + 1) := by
    have him (u : ℚ) (hu : u ∈ s) : bin u ∈ Finset.range (⌊L⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_of_le_one_right hL (hw u (hs hu)).2)))
    rw [← Finset.card_range (⌊L⌋₊ + 1)]
    apply Finset.card_le_mul_card_image_of_maps_to him
    intro k _
    apply grid_card_le hf
    intro x hx
    have hx' (i : Fin n) : x i ∈ S ∧ bin (x i) = k :=
      ⟨hs (Finset.mem_filter.mp (hx i)).1,(Finset.mem_filter.mp (hx i)).2⟩
    by_contra hne
    obtain ⟨a,b,hab⟩ := hsep x (fun i => (hx' i).1) hne
    rw [mul_sub] at hab
    exact (same_bin (mul_nonneg hL (hw _ (hx' a).1).1)
      ((hx' a).2.trans (hx' b).2.symm)).not_ge hab
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h
      (f.totalDegree * (⌊L⌋₊ + 1) + 1)
    have := hbound s hs
    omega
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact hbound hfin.toFinset (by simp)

/-- The chart version of Lemma 2.1 with the constant independent of Y. -/
theorem chart_spacing {n : ℕ} [NeZero n] {τ : ℝ} (hn : 3 ≤ n) (hτ : 0 < τ)
    (ht : τ ≤ 1) (hd : DiagonalBound n τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → (chartSet τ Y).Finite ∧
      ((chartSet τ Y).ncard : ℝ) ≤ C * Y ^ alpha n := by
  obtain ⟨f,K,hf,hK,hsep⟩ := separation_of_diagonalBound hn hτ ht hd
  refine ⟨f.totalDegree * (K + 1),by positivity,?_⟩
  intro Y hY
  have hp : 0 < Y := zero_lt_one.trans_le hY
  have hh (u : ℚ) (hu : u ∈ chartSet τ Y) :
      0 ≤ (u : ℝ)^τ ∧ (u : ℝ)^τ ≤ 1 :=
    ⟨Real.rpow_nonneg hu.2.1.le _,Real.rpow_le_one hu.2.1.le (hu.2.2.trans (by norm_num)) hτ.le⟩
  have hL : 0 ≤ K * Y ^ alpha n := by positivity
  obtain ⟨hfin,hcard⟩ := packed_card_le hf hL (w := fun u => (u : ℝ)^τ) hh (hsep Y hY)
  refine ⟨hfin,?_⟩
  have hnat := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hnat
  refine hnat.trans ?_
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Nat.floor_le hL) (Real.one_le_rpow hY (zero_le_one.trans (one_le_alpha hn))))
    (Nat.cast_nonneg _)

theorem chart_spacing_of_truncated {W : Type*} [TopologicalSpace W] {H : HeightData W}
    {n : ℕ} [NeZero n] (G : ChartComparison H n) (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (ht : τ ≤ 1) (hA : TruncatedInequality H τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → (chartSet τ Y).Finite ∧
      ((chartSet τ Y).ncard : ℝ) ≤ C * Y ^ alpha n :=
  chart_spacing hn hτ ht (diagonalBound_of_truncated G hn hτ hA)

end Conductor.Diagonal
