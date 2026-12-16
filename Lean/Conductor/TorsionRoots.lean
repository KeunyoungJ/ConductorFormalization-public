module

public import Conductor.SmallTorsion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The converse direction for the division polynomials in characteristic
zero. The number of distinct abscissas alone forces rank two once the
torsion subgroup has order ℓ^d, d ≤ 2. -/

@[expose] public noncomputable section

namespace Conductor.Local

open WeierstrassCurve Affine Polynomial

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {W : Affine F}

private theorem exists_above (hΔ : W.Δ ≠ 0) (x : F) : ∃ y, W.Nonsingular x y := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
    ((W.a₁ * x + W.a₃)^2 + 4 * (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) (by decide : 0 < 2)
  refine ⟨(t - W.a₁*x - W.a₃)/2, (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_⟩
  rw [equation_iff]
  linear_combination ht / 4

omit [CharZero F] [IsAlgClosed F] in
private theorem derivative_two (W : Affine F) (x : F) :
    W.Ψ₂Sq.derivative.eval x = 12 * x^2 + 2 * W.b₂ * x + 2 * W.b₄ := by
  norm_num [Ψ₂Sq,derivative_mul,derivative_X_pow]
  ring

private theorem simple_two (hΔ : W.Δ ≠ 0) (x : F) (hx : W.Ψ₂Sq.eval x = 0) :
    W.Ψ₂Sq.derivative.eval x ≠ 0 := by
  obtain ⟨y,hy⟩ := exists_above hΔ x
  rw [Ψ₂Sq_eq,eval_toPoly_twoTorsionPolynomial, den_duplication_eq hy.1] at hx
  have hd := sq_eq_zero_iff.mp hx
  have hn := ((W.nonsingular_iff' x y).mp hy).2.resolve_right (not_not.mpr hd)
  rw [derivative_two,b₂,b₄]
  intro he
  apply hn
  linear_combination -he / 4 + W.a₁ * hd / 2

private theorem disjoint_roots (hΔ : W.Δ ≠ 0) (x : F) (hx : W.Ψ₃.eval x = 0) :
    W.Ψ₂Sq.eval x ≠ 0 := by
  intro h
  apply simple_two hΔ x h
  apply sq_eq_zero_iff.mp
  rw [derivative_two]
  rw [Ψ₂Sq_eq, eval_toPoly_twoTorsionPolynomial] at h
  simp only [Ψ₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at hx
  linear_combination (48*x + 4*W.b₂)*h - 16*hx + 4*W.b_relation

theorem division_separable (hΔ : W.Δ ≠ 0) :
    W.Ψ₂Sq.Separable ∧ W.Ψ₃.Separable := by
  constructor
  · rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
    intro x
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
    exact or_iff_not_imp_left.mpr fun h => simple_two hΔ x (not_not.mp h)
  · rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
    intro x
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
    have he : W.Ψ₃.derivative.eval x = 3 * W.Ψ₂Sq.eval x := by
      norm_num [Ψ₃,Ψ₂Sq,derivative_mul,derivative_X_pow]
      ring
    rw [he]
    exact or_iff_not_imp_left.mpr fun h =>
      mul_ne_zero (by norm_num) (disjoint_roots hΔ x (not_not.mp h))

variable [DecidableEq F]

theorem three_torsion_of_root (hΔ : W.Δ ≠ 0) (x : F) (hx : W.Ψ₃.IsRoot x) :
    ∃ y, ∃ h : W.Nonsingular x y, 3 • Point.some x y h = 0 := by
  obtain ⟨y,hy⟩ := exists_above hΔ x
  have hd := disjoint_roots hΔ x hx
  rw [Ψ₂Sq_eq, eval_toPoly_twoTorsionPolynomial] at hd
  have hn := (den_duplication_eq_zero_iff hy.1).not.mp hd
  have he : W.addX x x (W.slope x x y y) = x := by
    rw [addX_self_of_Y_ne hy.1 hn,div_eq_iff hd]
    simp only [IsRoot.def,Ψ₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at hx
    linear_combination -hx
  refine ⟨y,hy,?_⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul,two_nsmul,add_eq_zero_iff_eq_neg]
  have hor : Point.some x y hy + Point.some x y hy = Point.some x y hy ∨
      Point.some x y hy + Point.some x y hy = -Point.some x y hy := by
    rw [Point.add_self_of_Y_ne hn]
    exact Point.X_eq_iff.mp he
  exact hor.resolve_left fun h => Point.some_ne_zero hy (add_left_cancel (h.trans (add_zero _).symm))

theorem many_abscissas (p : ℕ) (hΔ : W.Δ ≠ 0) :
    ∃ s : Finset F, auxPrime p < s.card ∧
      ∀ x ∈ s, ∃ y, ∃ h : W.Nonsingular x y, auxPrime p • Point.some x y h = 0 := by
  obtain ⟨h₂,h₃⟩ := division_separable hΔ
  by_cases hp : p = 2
  · rw [auxPrime,ite_eq_left hp]
    refine ⟨W.Ψ₃.roots.toFinset, ?_, ?_⟩
    · rw [Multiset.toFinset_card_of_nodup (nodup_roots h₃),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_Ψ₃ _ (by norm_num)]
      decide
    · exact fun x hx => three_torsion_of_root hΔ x
        ((mem_roots (W.Ψ₃_ne_zero (by norm_num))).mp (Multiset.mem_toFinset.mp hx))
  · rw [auxPrime,ite_eq_right hp]
    refine ⟨W.Ψ₂Sq.roots.toFinset, ?_, ?_⟩
    · rw [Multiset.toFinset_card_of_nodup (nodup_roots h₂),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_Ψ₂Sq _ (by norm_num)]
      decide
    · intro x hx
      rw [Multiset.mem_toFinset,mem_roots (W.Ψ₂Sq_ne_zero (by norm_num)), Ψ₂Sq_eq] at hx
      simpa only [two_nsmul] using
        (Point.isRoot_twoTorsionPolynomial_iff inferInstance hΔ x).mp hx

end Conductor.Local
