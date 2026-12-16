module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! Integral chart identities for the two blowups in v2 §2.
The normal coordinates are numbered with the pivot first. Coordinates
along the centre are unchanged. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

variable {r : ℕ} [NeZero r]

/-- Normal part of the chart map, in codimension r. -/
def normalMap (i : Fin r) : MvPolynomial (Fin r) ℤ :=
  if i = 0 then X 0 else X 0 * X i

def normalJacobian (r : ℕ) [NeZero r] : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℤ) :=
  Matrix.of fun i j => pderiv j (normalMap i)

theorem normalJacobian_det :
    (normalJacobian r).det = X 0 ^ (r - 1) := by
  have ht : (normalJacobian r).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hj : (0 : Fin r) ≠ j := (lt_of_le_of_lt (Fin.zero_le i) h).ne
    by_cases hi : i = 0 <;>
      simp [normalJacobian, normalMap, hi, pderiv_X, hj, h.ne]
  rw [Matrix.det_of_isLowerTriangular _ ht, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
  have h0 : normalJacobian r 0 0 = 1 := by simp [normalJacobian, normalMap]
  rw [h0, one_mul]
  trans ∏ _i ∈ (Finset.univ : Finset (Fin r)).erase 0, (X 0 : MvPolynomial (Fin r) ℤ)
  · apply Finset.prod_congr rfl
    intro i hi
    have h := (Finset.mem_erase.mp hi).1
    simp [normalJacobian, normalMap, h, pderiv_X, Ne.symm h]
  · simp [Finset.card_erase_of_mem]

variable {R : Type*} [CommRing R]

/-- Total versus reduced boundary on the first blowup chart. -/
theorem boundary_pullback (z : R) (w : Fin r → R) (hw : w 0 = 1) :
    (∏ i, z * w i) = z ^ (r - 1) * (z * ∏ i ∈ Finset.univ.erase 0, w i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_prod_erase _ w (Finset.mem_univ 0), hw, one_mul,
    ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos r)]

/-- In the first chart the differences generate the ideal z (w_i - 1).
This works also along z = 0, without cancelling z at a point. -/
theorem diagonal_ideal_first (z : R) (w : Fin r → R) (hw : w 0 = 1) :
    Ideal.span (Set.range fun ij : Fin r × Fin r => z * w ij.1 - z * w ij.2) =
      Ideal.span (Set.range fun i => z * (w i - 1)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    have h (k : Fin r) : z * (w k - 1) ∈ Ideal.span (Set.range fun i => z * (w i - 1)) :=
      Ideal.subset_span ⟨k,rfl⟩
    change z * w i - z * w j ∈ _
    rw [show z * w i - z * w j = z * (w i - 1) - z * (w j - 1) by ring]
    exact sub_mem (h i) (h j)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    exact ⟨(i,0), by simp [hw, mul_sub]⟩

/-- In the second chart w_i = 1 + v e_i with e_0 = 0 and e_j = 1.
The total diagonal ideal has a single first exceptional factor and a
single new exceptional factor. -/
theorem diagonal_ideal_second (z v : R) (e : Fin r → R) (j : Fin r)
    (he : e 0 = 0) (hj : e j = 1) :
    Ideal.span (Set.range fun ij : Fin r × Fin r =>
      z * (1 + v * e ij.1) - z * (1 + v * e ij.2)) = Ideal.span {z * v} := by
  rw [diagonal_ideal_first z (fun i => 1 + v * e i) (by simp [he])]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact ⟨e i, by ring⟩
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = z * v)
    exact Ideal.subset_span ⟨j, by simp [hj]⟩

end Conductor.Diagonal
