module

public import Conductor.Asymptotic
public import Conductor.HeightMoment
public import Conductor.MobiusTruncation
public import Conductor.LargePrimeSquare
public import Conductor.GraphVojta
public import Conductor.ConductorFormulas
import Mathlib.Tactic.NormNum

/-! Assembly at n = 100, first for an abstract comparison, then on the
closed Segre graph with the local inputs written as explicit formulas. -/

@[expose] public noncomputable section

namespace Conductor

open PrimitiveModel Diagonal Filter Asymptotics
open scoped Topology

structure BoxEstimates (h : ArithmeticInputs) : Prop where
  lattice : ∃ C : ℝ, 0 ≤ C ∧ LatticeDiscrepancy C
  largeRatio : (fun X => ((large (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
    fun X : ℝ => X ^ ((13 / 2 + 2 / 97) / 8 : ℝ)
  fixed : ∀ q : ℕ, 0 < q →
    Tendsto (fun X => (fiber (conductor h ∘ classOf) X q).ncard / mainScale X) atTop
      (𝓝 (realVolume * mainScale ((q : ℝ) / 16) * fixedDensity (localDensity h) q))

theorem moment_at_99_97 (h : ArithmeticInputs) {W : Type*} [TopologicalSpace W]
    {H : HeightData W} (G : ChartComparison H 100)
    (hA : TruncatedInequality H (1/10^4)) :
    Summable (regularWeight (conductor h ∘ classOf) (99/97)) :=
  moment_of_truncated h G (by decide) (by norm_num) (by norm_num) hA
    (by norm_num [alpha]) moment_parameters.2.le

theorem conductorAsymptotic_of_truncated_and_box (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    {W : Type*} [TopologicalSpace W] {H : HeightData W}
    (G : ChartComparison H 100) (hA : TruncatedInequality H (1/10^4))
    (box : BoxEstimates h) : ConductorAsymptotic h := by
  obtain ⟨C,hC,hl⟩ := box.lattice
  exact conductorAsymptotic_of_countingEstimates h hs
    (C := realVolume + 2*C) ⟨moment_at_99_97 h G hA,box.largeRatio,box.fixed,
      majorant_of_discrepancy h hC hl⟩

theorem verifiedBoxEstimates (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p) : BoxEstimates h where
  lattice := ⟨48, by norm_num, latticeDiscrepancy_48⟩
  largeRatio := largeRatio_of_largePrimeSquare h largePrimeSquare_estimate
  fixed := fun _ hq => fixed_of_squareTail h hs
    (squareTail_of_largePrimeSquare largePrimeSquare_estimate) hq

/-- The global count and formula (10), with all estimates inside the height
box proved. The hypotheses are the local conductor theory and the application
of OpenAI Theorem A to the geometric model. -/
theorem conductorAsymptotic_of_truncated (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    {W : Type*} [TopologicalSpace W] {H : HeightData W}
    (G : ChartComparison H 100) (hA : TruncatedInequality H (1/10^4)) :
    ConductorAsymptotic h :=
  conductorAsymptotic_of_truncated_and_box h hs G hA (verifiedBoxEstimates h hs)

/-- With the arithmetic interface unchanged, only the particular
truncated inequality on the specified graph is required. -/
theorem conductorAsymptotic_of_graph (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (hA : TruncatedInequality (Graph.schemeData 100) (1/10^4)) : ConductorAsymptotic h :=
  conductorAsymptotic_of_truncated h hs (Graph.schemeComparison (by decide)) hA

/-- Version with the journal consequences separated. No witness for
the Swan conductor or chart comparison occurs among the hypotheses.
The geometric input is discharged by Graph.truncated100_of_theoremA. -/
theorem conductorAsymptotic_of_graph_and_formulas
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (hA : TruncatedInequality (Graph.schemeData 100) (1/10^4)) :
    ConductorAsymptotic (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) :=
  conductorAsymptotic_of_graph _ hs hA

/-- The same reduction with the log canonical projective height and
the prime support on primitive integral coordinates written explicitly. -/
theorem conductorAsymptotic_of_projective_and_formulas
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (hA : Graph.ProjectiveTruncation 100 (1/10^4)) :
    ConductorAsymptotic (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) :=
  conductorAsymptotic_of_graph_and_formulas ho hb hs
    ((Graph.projectiveTruncation_iff (by decide) _).mp hA)

/-- The conditional count with contact on the fixed projective integral
model. A finite set of omitted primes is absorbed by the constant. -/
theorem conductorAsymptotic_of_integral_and_formulas
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (S : Finset ℕ) (hA : Graph.IntegralTruncation 100 (1/10^4) S) :
    ConductorAsymptotic (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) :=
  conductorAsymptotic_of_graph_and_formulas ho hb hs
    ((Graph.integralTruncation_iff (by decide) _ S).mp hA)

/-- v2, Theorem 1.1 and (10), from the rational-point case of
OpenAI Theorem A and the three local arithmetic inputs. The graph,
its heights, the truncation and the counting estimates are internal. -/
theorem conductorAsymptotic_of_theoremA_and_formulas
    (hA : OpenAITheoremA)
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p) :
    ConductorAsymptotic (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) :=
  conductorAsymptotic_of_graph_and_formulas ho hb hs (Graph.truncated100_of_theoremA hA)

/-- v2, Lemma 2.1, with real tolerance. Decreasing the tolerance to a
positive rational only strengthens the inequality since the base height is nonnegative. -/
theorem graph_spacing_of_theoremA (hA : OpenAITheoremA) {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ) (ht : τ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → (admissible τ Y).Finite ∧
      ((admissible τ Y).ncard : ℝ) ≤ C * Y ^ alpha n := by
  have hn' : 2 ≤ n := le_trans (by decide) hn
  obtain ⟨ε,hε,hετ⟩ := exists_rat_btwn hτ
  obtain ⟨Z,C,hZ,hne,hD,h⟩ :=
    Graph.truncated_of_theoremA hA hn' (show 0 < ε by exact_mod_cast hε)
  apply spacing_of_truncated (Graph.schemeComparison hn') hn hτ ht
  refine ⟨Z,C,hZ,hne,hD,fun P hP => (h P hP).trans ?_⟩
  have hL : 0 ≤ (Graph.schemeData n).big P := by
    change 0 ≤ Graph.baseHeight P
    unfold Graph.baseHeight
    positivity
  linarith [mul_le_mul_of_nonneg_right hετ.le hL]

/-- v2, Lemma 2.2, with the dimension chosen for the given exponent. -/
theorem rational_series_of_theoremA (hA : OpenAITheoremA) {s δ : ℝ}
    (hs : 1 < s) (hδ : 0 < δ) : Summable (seriesWeight s δ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / (s - 1))
  let n := m + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  let : NeZero n := ⟨by omega⟩
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm' : (m : ℝ) ≤ (n : ℝ) - 2 := by
    dsimp [n]
    push_cast
    linarith
  have ha : alpha n < s := by
    rw [alpha, div_lt_iff₀ hn2]
    have hmul := ((div_lt_iff₀ hs1).mp hm).trans_le
      (mul_le_mul_of_nonneg_right hm' hs1.le)
    nlinarith only [hmul]
  let τ : ℝ := min (1/4) (δ / (2*s))
  have ht : 0 < τ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht' : τ < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ' : 2*s*τ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*s)).mp (min_le_right _ _)
  obtain ⟨C,hC,h⟩ := graph_spacing_of_theoremA hA hn ht ht'
  exact series_of_spacing hs0 ha hδ' hC h

/-- v2, Proposition 3.1, for every s > 1 with the two exceptional
j-invariants omitted. -/
theorem height_moment_of_theoremA (hA : OpenAITheoremA) (h : ArithmeticInputs)
    {s : ℝ} (hs : 1 < s) : Summable (regularWeight (conductor h ∘ classOf) s) :=
  moment_of_series h hs (rational_series_of_theoremA hA hs (by linarith))

/-- Current manuscript, prop:tails (1). The constant is independent of both cutoffs. -/
theorem regularRatioTail_of_theoremA (hA : OpenAITheoremA) (h : ArithmeticInputs)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 < X → 0 < Y →
      (regularRatioTail (conductor h ∘ classOf) X Y).Finite ∧
      ((regularRatioTail (conductor h ∘ classOf) X Y).ncard : ℝ) ≤
        C * X ^ (5 / 6 + ε) / Y ^ (1 / 6 : ℝ) := by
  let N := conductor h ∘ classOf
  have hN : ∀ E, 0 < N E := fun E => conductor_pos N E (conductor_dvd h E)
  have hs : 1 < 1 + ε := lt_add_of_pos_right _ hε
  have hMoment := height_moment_of_theoremA hA h hs
  refine ⟨∑' E, regularWeight N (1 + ε) E, ?_, fun X Y hX hY => ?_⟩
  · apply tsum_nonneg
    intro E
    unfold regularWeight
    split <;> positivity
  · have htail := regularRatioTail_finite_and_ncard_le N hN hs hMoment hX hY
    rwa [show 1 + ε - 1 / 6 = 5 / 6 + ε by ring] at htail

/-- Current manuscript, prop:truncation. The constant and lower bound for X
are independent of Q. -/
theorem mobiusTruncation_of_theoremA (hA : OpenAITheoremA) (h : ArithmeticInputs)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ Q : ℝ, 1 ≤ Q → Q ≤ X ^ (1 / 2 : ℝ) →
      |(classCount (conductor h) X : ℝ) - mobiusTruncatedSum (conductor h ∘ classOf) X Q| ≤
        C * X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ) := by
  let N := conductor h ∘ classOf
  obtain ⟨M, hM, ht⟩ := regularRatioTail_of_theoremA hA h hε
  obtain ⟨M', hM', ht'⟩ := regularRatioTail_of_theoremA hA h (show 0 < ε / 2 by positivity)
  obtain ⟨D, hD, herr⟩ := regularBox_mobius_error N hε hM' (conductor_dvd h) ht'
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp (exceptional_conductor_isBigO h hε)
  refine ⟨M + |B| + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hB] with X hX haxis
  intro Q hQ hQX
  rw [classCount_eq]
  have hX₀ : 0 < X := by linarith
  have hQ₀ : 0 < Q := by linarith
  let T := regularBox N X (X * Q)
  let U := regularRatioTail N X Q
  have haxesFinite : (exceptional N X).Finite :=
    exceptional_finite_of_tame N X (fun E => conductor_pos _ E (conductor_dvd h E))
      (sq_dvd_conductor h)
  obtain ⟨hU, hUbound⟩ := ht X Q hX₀ hQ₀
  have hheightBox : T ⊆ heightBox (X * Q) := fun _ he => he.2.1
  have hbelow : T ⊆ below N X := fun _ he => he.1
  have hsub : below N X \ T ⊆ U ∪ exceptional N X := by
    intro E hE
    by_cases ha : E.val.A = 0
    · exact Or.inr ⟨hE.1, Or.inl ha⟩
    by_cases hb : E.val.B = 0
    · exact Or.inr ⟨hE.1, Or.inr hb⟩
    have hheight : X * Q < (E.val.height : ℝ) :=
      lt_of_not_ge (fun he => hE.2 ⟨hE.1, he, ha, hb⟩)
    exact Or.inl ⟨hE.1, ha, hb, (by
      rw [mul_comm Q]
      exact (mul_lt_mul_of_pos_right (show (N E : ℝ) < X from hE.1) hQ₀).trans hheight)⟩
  have hfin : (below N X).Finite := by
    have hcover : below N X ⊆ (U ∪ exceptional N X) ∪ T := by
      intro E he
      by_cases htE : E ∈ T
      · exact Or.inr htE
      · exact Or.inl (hsub ⟨he, htE⟩)
    exact ((hU.union haxesFinite).union ((finite_heightBox (X * Q)).subset hheightBox)).subset hcover
  have hcount : ((below N X).ncard : ℝ) =
      ((below N X \ T).ncard : ℝ) + (T.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_sdiff_add_ncard_of_subset hbelow hfin).symm
  have hdiff : ((below N X \ T).ncard : ℝ) ≤ (U.ncard : ℝ) + (exceptional N X).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hsub (hU.union haxesFinite)).trans (Set.ncard_union_le _ _)
  have haxis' : ((exceptional N X).ncard : ℝ) ≤ |B| * X ^ (1 / 2 + ε) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at haxis
    exact haxis.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hscale : X ^ (1 / 2 + ε) ≤ X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hQ₀ _)).mpr
    calc
      _ ≤ X ^ (1 / 2 + ε) * (X ^ (1 / 2 : ℝ)) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ₀.le hQX (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul hX₀.le, ← Real.rpow_add hX₀]
        exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  change |((below N X).ncard : ℝ) - mobiusTruncatedSum N X Q| ≤ _
  rw [hcount, add_sub_assoc]
  calc
    _ ≤ ((below N X \ T).ncard : ℝ) + |(T.ncard : ℝ) - mobiusTruncatedSum N X Q| := by
      have hnonneg : 0 ≤ ((below N X \ T).ncard : ℝ) := Nat.cast_nonneg _
      simpa only [abs_of_nonneg hnonneg] using
        abs_add_le ((below N X \ T).ncard : ℝ) ((T.ncard : ℝ) - mobiusTruncatedSum N X Q)
    _ ≤ _ := by
      have hal := haxis'.trans (mul_le_mul_of_nonneg_left hscale (abs_nonneg _))
      have he := herr X Q hX hQ hQX
      calc
        _ ≤ (M * X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ) +
            |B| * (X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ))) +
            D * X ^ (5 / 6 + ε) / Q ^ (1 / 6 : ℝ) :=
          add_le_add (hdiff.trans (add_le_add hUbound hal)) he
        _ = _ := by ring

end Conductor
