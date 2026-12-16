module

public import Conductor.LocalExponent
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A degree bound for the two auxiliary torsion groups. It suffices to
show the number of points is strictly less than ℓ³. No general theorem
on the structure of geometric elliptic curve torsion is required here. -/

@[expose] public noncomputable section

namespace Conductor.Local

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {W : Affine F}

theorem three_torsion_root {x y : F} (h : W.Nonsingular x y)
    (hp : 3 • Point.some x y h = 0) : W.Ψ₃.IsRoot x := by
  have ht : Point.some x y h + Point.some x y h = -Point.some x y h := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa only [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul,zero_smul,zero_add] using hp
  have hn : y ≠ W.negY x y := by
    intro he
    rw [Point.add_self_of_Y_eq he] at ht
    exact Point.some_ne_zero _ (neg_eq_zero.mp ht.symm)
  rw [Point.add_self_of_Y_ne hn,Point.neg_some] at ht
  have hx := (Point.some.inj ht).1
  rw [addX_self_of_Y_ne h.1 hn, div_eq_iff ((den_duplication_eq_zero_iff h.1).not.mpr hn)] at hx
  rw [IsRoot.def, Ψ₃]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  linear_combination -hx

variable [CharZero F]

/-- Possible x-coordinates. Both polynomials have nonzero leading
coefficient in characteristic zero. -/
theorem torsion_abscissas (p : ℕ) (W : Affine F) :
    ∃ s : Finset F, s.card * 2 + 1 < auxPrime p ^ 3 ∧
      ∀ x y (h : W.Nonsingular x y), auxPrime p • Point.some x y h = 0 → x ∈ s := by
  by_cases hp : p = 2
  · rw [auxPrime, ite_eq_left hp]
    refine ⟨W.Ψ₃.roots.toFinset, ?_, fun x y h he => Multiset.mem_toFinset.mpr
      ((mem_roots (W.Ψ₃_ne_zero (by norm_num))).mpr (three_torsion_root h he))⟩
    have ha := (Multiset.toFinset_card_le W.Ψ₃.roots).trans
      ((card_roots' _).trans W.natDegree_Ψ₃_le)
    omega
  · rw [auxPrime, ite_eq_right hp]
    refine ⟨W.Ψ₂Sq.roots.toFinset, ?_, ?_⟩
    · have ha := (Multiset.toFinset_card_le W.Ψ₂Sq.roots).trans
        ((card_roots' _).trans W.natDegree_Ψ₂Sq_le)
      omega
    · intro x y h he
      rw [two_nsmul] at he
      rw [Multiset.mem_toFinset,mem_roots (W.Ψ₂Sq_ne_zero (by norm_num)), Ψ₂Sq_eq]
      exact Point.isRoot_twoTorsionPolynomial_of_add_self h he

omit [CharZero F] in
private theorem two_over_x (W : Affine F) (x : F) :
    ∃ s : Finset W.Point, s.card ≤ 2 ∧ ∀ y (h : W.Nonsingular x y), Point.some x y h ∈ s := by
  by_cases he : ∃ y, W.Nonsingular x y
  · obtain ⟨y,h⟩ := he
    let P := Point.some x y h
    refine ⟨{P,-P},Finset.card_le_two,fun z hz => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Point.X_eq_iff.mp rfl
  · exact ⟨∅,by simp, fun y h => (he ⟨y,h⟩).elim⟩

theorem torsion_cover (p : ℕ) (W : Affine F) :
    ∃ s : Finset W.Point, s.card < auxPrime p ^ 3 ∧
      ∀ P : W.Point, auxPrime p • P = 0 → P ∈ s := by
  obtain ⟨s,hs,hroot⟩ := torsion_abscissas p W
  choose t ht hmem using two_over_x W
  refine ⟨insert 0 (s.biUnion t), ?_,?_⟩
  · have hcard : (s.biUnion t).card ≤ s.card * 2 := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using (Finset.sum_le_sum (s := s) fun i _ => ht i)
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) ((Nat.add_le_add_right hcard 1).trans_lt hs)
  · rintro (_ | ⟨x,y,h⟩) he
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hroot x y h he,hmem x y h⟩)

end Conductor.Local
