module

public import Conductor.ChartJacobian
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-! A Jacobian test for simple normal crossings on polynomial charts.
A row may contain disjoint smooth components. At a prime we retain the
rows through it and complete them to coordinates using the other variables.
The squarefree proof is independent of the choice of prime. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open Finset MvPolynomial

variable {n : ℕ}

abbrev PolynomialRing (n : ℕ) := MvPolynomial (Fin n) ℚ

def jacobianDet (f : Fin n → PolynomialRing n) : PolynomialRing n :=
  (Matrix.of fun i j => pderiv j (f i)).det

/-- A local equation up to a unit, with a nonsingular system of parameters
for the factors through each point of affine space. -/
def CrossingsAt (B : PolynomialRing n) (P : PrimeSpectrum (PolynomialRing n)) : Prop :=
  ∃ (y : Fin n → PolynomialRing n) (s : Finset (Fin n)) (u : PolynomialRing n),
    B = u * ∏ i ∈ s, y i ∧ u ∉ P.asIdeal ∧ jacobianDet y ∉ P.asIdeal ∧
      ∀ i ∈ s, y i ∈ P.asIdeal

structure TriangularBoundary (n : ℕ) where
  row : Fin n → PolynomialRing n
  level : Fin n → ℕ
  triangular : ∀ i j, i ≠ j → level i ≤ level j → pderiv j (row i) = 0
  transverse : ∀ i, IsCoprime (row i) (pderiv i (row i))

theorem coprime_derivative_mul {i : Fin n} {f g : PolynomialRing n}
    (h : IsCoprime f g) (hf : IsCoprime f (pderiv i f)) (hg : IsCoprime g (pderiv i g)) :
    IsCoprime (f * g) (pderiv i (f * g)) := by
  rw [pderiv_mul]
  exact ((hf.mul_right h).add_mul_left_right _).mul_left
    ((h.symm.mul_right hg).mul_add_right_right _)

theorem variable_pair_transverse (i : Fin n) :
    IsCoprime (X i * (X i - 1) : PolynomialRing n)
      (pderiv i (X i * (X i - 1))) := by
  apply coprime_derivative_mul
  · exact ⟨1,-1,by ring⟩
  · simp [isCoprime_one_right]
  · simp [isCoprime_one_right]

namespace TriangularBoundary

variable (T : TriangularBoundary n)

def equation := ∏ i, T.row i

private theorem row_squarefree (i : Fin n) : Squarefree (T.row i) := by
  rintro d ⟨b,hb⟩
  apply (T.transverse i).isUnit_of_dvd'
  · rw [hb]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [hb,pderiv_mul,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

private theorem relPrime_of_le {i j : Fin n} (hij : i ≠ j) (hle : T.level i ≤ T.level j) :
    IsRelPrime (T.row i) (T.row j) := by
  intro d hd he
  obtain ⟨a,ha⟩ := hd
  have hrel : IsRelPrime d a := IsRelPrime.of_squarefree_mul (ha ▸ T.row_squarefree i)
  have hzero := T.triangular i j hij hle
  rw [ha,pderiv_mul] at hzero
  have hd' : d ∣ pderiv j d := by
    apply hrel.dvd_of_dvd_mul_right
    rw [eq_neg_of_add_eq_zero_left hzero]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  apply (T.transverse j).isUnit_of_dvd' he
  obtain ⟨b,hb⟩ := he
  rw [hb,pderiv_mul]
  exact dvd_add (dvd_mul_of_dvd_left hd' _) (dvd_mul_right _ _)

theorem squarefree : Squarefree T.equation := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ h
    rcases le_total (T.level i) (T.level j) with hle | hle
    · exact T.relPrime_of_le h hle
    · exact (T.relPrime_of_le h.symm hle).symm
  · exact fun i _ => T.row_squarefree i

theorem radical : (Ideal.span {T.equation}).IsRadical :=
  isRadical_iff_span_singleton.mp T.squarefree.isRadical

private theorem det_of_level (y : Fin n → PolynomialRing n)
    (ht : ∀ i j, i ≠ j → T.level i ≤ T.level j → pderiv j (y i) = 0) :
    jacobianDet y = ∏ i, pderiv i (y i) := by
  rw [jacobianDet,Matrix.det_apply,sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have hz : (∏ i, pderiv i (y (σ i))) = 0 := by
      by_contra hn
      have hl (i : Fin n) (hi : σ i ≠ i) : T.level i < T.level (σ i) :=
        lt_of_not_ge fun h => (prod_ne_zero_iff.mp hn i (mem_univ i)) (ht _ _ hi h)
      have hs : ∑ i, T.level i < ∑ i, T.level (σ i) := by
        apply sum_lt_sum
        · intro i _
          by_cases h : σ i = i
          · rw [h]
          · exact (hl i h).le
        · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (σ : Fin n → Fin n) ≠ id from
            fun he => hσ (Equiv.ext (congrFun he)))
          exact ⟨i,mem_univ _,hl i hi⟩
      exact (Equiv.sum_comp σ T.level).not_gt hs
    simp only [Matrix.of_apply,hz,smul_zero]
  · simp

theorem crossings (P : PrimeSpectrum (PolynomialRing n)) : CrossingsAt T.equation P := by
  classical
  let s := univ.filter fun i => T.row i ∈ P.asIdeal
  let y (i : Fin n) := if i ∈ s then T.row i else X i
  have ht (i j : Fin n) (hij : i ≠ j) (hle : T.level i ≤ T.level j) :
      pderiv j (y i) = 0 := by
    unfold y
    split
    · exact T.triangular _ _ hij hle
    · simp [pderiv_X,hij]
  refine ⟨y,s,∏ i ∈ univ \ s, T.row i,?_,?_,?_,?_⟩
  · have hy : ∏ i ∈ s, y i = ∏ i ∈ s, T.row i :=
      prod_congr rfl fun i hi => ite_eq_left hi
    rw [hy,prod_sdiff (subset_univ _)]
    rfl
  · intro h
    obtain ⟨i,hi,hmem⟩ := P.isPrime.prod_mem_iff.mp h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hmem⟩)
  · rw [T.det_of_level y ht]
    intro h
    obtain ⟨i,_,hi⟩ := P.isPrime.prod_mem_iff.mp h
    by_cases hs : i ∈ s
    · rw [show y i = T.row i from ite_eq_left hs] at hi
      obtain ⟨a,b,he⟩ := T.transverse i
      apply P.isPrime.ne_top
      rw [Ideal.eq_top_iff_one,← he]
      exact P.asIdeal.add_mem (Ideal.mul_mem_left _ _ (mem_filter.mp hs).2)
        (Ideal.mul_mem_left _ _ hi)
    · rw [show y i = X i from ite_eq_right hs,pderiv_X_self] at hi
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hi)
  · intro i hi
    rw [show y i = T.row i from ite_eq_left hi]
    exact (mem_filter.mp hi).2

end TriangularBoundary

end Conductor.Diagonal
