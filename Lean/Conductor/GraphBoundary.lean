module

public import Conductor.GraphModel
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Integral equations for the support of the marked boundary. On a
Segre tensor every slice in the ith coordinate is proportional to the
ith homogeneous pair. This tests the support, not its multiplicity. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {R : Type} [CommRing R]

def slice (k : Index n) (i : Fin n) (b : Bool) : Index n :=
  (Function.update k.1 i b,k.2)

def test (v : Index n → R) (i : Fin n) (k : Index n) : R :=
  v (slice k i true) * v (slice k i false) *
    (v (slice k i true) - v (slice k i false))

def marked (v : Index n → R) : Prop := ∃ i, ∀ k, test v i k = 0

def cubic (i : Fin n) (k : Index n) : MvPolynomial (Index n) ℚ := test X i k

theorem cubic_homogeneous (i : Fin n) (k : Index n) : (cubic i k).IsHomogeneous 3 :=
  ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _)).mul
    ((isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _))

def boundary (n : ℕ) : Set (Model n) :=
  ⋃ i : Fin n, Subtype.val ⁻¹'
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Index n) ℚ) (Set.range (cubic i))

theorem boundary_closed (n : ℕ) : IsClosed (boundary n) :=
  isClosed_iUnion_of_finite fun _ => (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage
    continuous_subtype_val

theorem point_boundary_iff (p : Rational n) : p.point ∈ boundary n ↔ marked p.vector := by
  rw [boundary, Set.mem_iUnion]
  apply exists_congr
  intro i
  change Set.range (cubic i) ⊆
    ((Parametrization.point p.vector p.nz).asHomogeneousIdeal : Set _) ↔ _
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro k
  rw [SetLike.mem_coe, Parametrization.point_mem_iff _ _ (cubic_homogeneous i k)]
  simp only [cubic,test, map_mul,map_sub,eval_X]

theorem slice_segre (a b : Fin n → R) (v : Directions n R) (k : Index n)
    (i : Fin n) (t : Bool) :
    segre a b v (slice k i t) = (if t then a i else b i) *
      ((∏ j ∈ univ.erase i, if k.1 j then a j else b j) * v.tensor k.2) := by
  unfold segre slice
  dsimp
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), mul_assoc]
  simp only [Function.update_self]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (mem_erase.mp hj).1]

/-- Works over Q and over every residue field, independently of the
four directions, including when their unreduced formulas vanish. -/
theorem marked_segre_iff [IsDomain R] (a b : Fin n → R) (v : Directions n R)
    (h : segre a b v ≠ 0) :
    marked (segre a b v) ↔ ∃ i, a i = 0 ∨ b i = 0 ∨ a i = b i := by
  apply exists_congr
  intro i
  let r (k : Index n) := (∏ j ∈ univ.erase i, if k.1 j then a j else b j) * v.tensor k.2
  have he (k : Index n) : test (segre a b v) i k =
      a i * b i * (a i - b i) * r k ^ 3 := by
    simp only [test, slice_segre, r, Bool.false_eq_true, ↓reduceIte]
    ring
  constructor
  · intro hh
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    have hr : r k ≠ 0 := by
      have hx : segre a b v (slice k i (k.1 i)) ≠ 0 := by
        simpa [slice] using hk
      rw [slice_segre] at hx
      exact right_ne_zero_of_mul hx
    have hz := hh k
    rw [he] at hz
    simpa only [mul_eq_zero,sub_eq_zero, or_assoc] using
      (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 3 hr)
  · intro hh k
    rw [he]
    rcases hh with h | h | h <;> simp [h]

theorem rational_boundary_iff (p : Rational n) : p.point ∈ boundary n ↔
    ∃ i, p.base i = none ∨ p.base i = some 0 ∨ p.base i = some 1 := by
  rw [point_boundary_iff,Frame.vector,marked_segre_iff _ _ _ p.nz]
  apply exists_congr
  intro i
  cases p.base i <;> simp

theorem lift_off_boundary [NeZero n] (x : {x : Fin n → ℚ // OpenTuple x}) :
    (lift x).point ∉ boundary n := by
  rw [rational_boundary_iff]
  simp [lift,frame, (x.property.1 _).1, (x.property.1 _).2]

def reduced (p : ℕ) (x : Fin n → ℚ) (v : Directions n (ZMod p)) : Index n → ZMod p :=
  segre (fun i => (x i).num) (fun i => (x i).den) v

theorem reduced_marked_iff (p : ℕ) [Fact p.Prime] (x : Fin n → ℚ)
    (v : Directions n (ZMod p)) (hv : reduced p x v ≠ 0) :
    marked (reduced p x v) ↔ ∃ i, MeetsMark p (x i) :=
  marked_segre_iff _ _ _ hv

theorem contact_iff [NeZero n] (p : ℕ) [hp : Fact p.Prime]
    (x : {x : Fin n → ℚ // OpenTuple x}) (v : Directions n (ZMod p))
    (hv : reduced p x.val v ≠ 0) :
    marked (reduced p x.val v) ↔ p ∈ contactPrimes x.val := by
  rw [reduced_marked_iff _ _ _ hv, contactPrimes,mem_biUnion]
  exact exists_congr fun i => by
    rw [meetsMark_iff hp.out (x.property.1 i).1 (x.property.1 i).2, and_iff_right (mem_univ _)]

end Conductor.Diagonal.Graph
