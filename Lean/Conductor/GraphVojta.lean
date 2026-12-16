module

public import Conductor.VojtaInput
import Mathlib.Tactic.NormNum

/-! v2 §2, eq:vojta. Verify the input of the rational-point case
of Theorem A on the closed graph and apply it to the integral sections.
The only external assumption here is Diagonal.OpenAITheoremA. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Parametrization

variable {n : ℕ}

instance finitePivot (n : ℕ) : Finite (Pivot n) :=
  Finite.of_injective (fun p : Pivot n => (p.i,p.j)) (by
    rintro ⟨i,j,h⟩ ⟨i',j',h'⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl)

def vojtaModel (n : ℕ) : Vojta.Model (toSpec n) (boundaryIdeal n) where
  space := integralScheme n
  base := integralToSpec n
  proper := integral_proper n
  generic := genericEmbedding n
  fibre := genericFiber_pullback n
  divisor := integralBoundaryIdeal n
  boundary := genericBoundary_pullback n

variable [NeZero n]

theorem vojtaPair (hn : 2 ≤ n) :
    Vojta.ProjectivePair (toSpec n) (boundaryIdeal n) n where
  integral := integral hn
  proper := proper n
  projective := ⟨Index n,inferInstance,embedding n,closedImmersion n,rfl⟩
  smooth := smooth_toSpec n
  reduced := boundary_reduced n
  crossings := boundary_hasEtaleCrossingCharts n

theorem log_difference_isLogCanonical (hn : 2 ≤ n) :
    (atlas n).IsLogCanonical ((logWeight n).bundle n).difference.frame (boundaryIdeal n) := by
  rw [funext (((logWeight n).bundle n).difference_frame)]
  exact log_bundle_isLogCanonical hn

theorem base_difference_big (n : ℕ) [NeZero n] :
    (atlas n).BigBySections (baseWeight.bundle n).difference.frame := by
  rw [funext ((baseWeight.bundle n).difference_frame)]
  exact base_bundle_big n

theorem ProjectiveWeight.difference_height (w : ProjectiveWeight) (P : Rational n)
    (k : Index n) (hk : P.vector k ≠ 0) :
    (w.bundle n).difference.height P.toMorphism = w.evaluatedHeight P k hk := by
  rw [CartierAtlas.Presentation.difference_height,w.bundle_height,w.evaluatedHeight_eq]

/-- The inequality for *all* rational morphisms into the graph and the
given presentation by pairs of systems of generating sections. -/
theorem vojta_inequality (hA : OpenAITheoremA) (hn : 2 ≤ n) {ε : ℚ} (hε : 0 < ε) :
    Vojta.Inequality (vojtaModel n) ((logWeight n).bundle n).difference.height
      (baseWeight.bundle n).difference.height ε :=
  hA _ _ _ (vojtaPair hn) (vojtaModel n) (atlas n) _ _
    (log_difference_isLogCanonical hn) (base_difference_big n) ε hε

/-- Supply the actual integral section and finite contact set for
each represented rational point. No excluded finite places. -/
theorem integralTruncation_of_theoremA (hA : OpenAITheoremA) (hn : 2 ≤ n)
    {ε : ℚ} (hε : 0 < ε) : IntegralTruncation n (ε : ℝ) ∅ := by
  obtain ⟨Z,C,hZ,hne,hD,_,h⟩ := vojta_inequality hA hn hε
  rw [boundary_range] at hD
  refine ⟨Z,C,hZ,hne,hD,fun P hP k hk r => ?_⟩
  have hN : P.point ∉ boundary n := by
    rw [P.toMorphism_apply] at hP
    exact fun hb => hP (hD hb)
  let T := (schemeData n).contact P
  have ht (p : ℕ) : p ∈ T ↔ IntegralContact P r p := (integralContact_iff P r hN p).symm
  have he := h P.toMorphism P.toMorphism_over hP (P.integralSection r)
    (P.integralSection_over r) (P.integralSection_generic r) T ht
  rw [ProjectiveWeight.difference_height _ P k hk,ProjectiveWeight.difference_height _ P k hk] at he
  exact ⟨T,fun p => by simp only [ht,Finset.notMem_empty,not_false_eq_true,and_true],he⟩

theorem truncated_of_theoremA (hA : OpenAITheoremA) (hn : 2 ≤ n)
    {ε : ℚ} (hε : 0 < ε) : TruncatedInequality (schemeData n) (ε : ℝ) :=
  (integralTruncation_iff hn _ ∅).mp (integralTruncation_of_theoremA hA hn hε)

theorem truncated100_of_theoremA (hA : OpenAITheoremA) :
    TruncatedInequality (schemeData 100) (1/10^4) := by
  have he : ((1 / 10 ^ 4 : ℚ) : ℝ) = 1 / 10 ^ 4 := by norm_num
  rw [← he]
  exact truncated_of_theoremA hA (by decide) (by norm_num)

end Conductor.Diagonal.Graph
