module

public import Conductor.DiagonalReduction
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Algebra.MvPolynomial.Funext

/-! Projective closure of a polynomial parametrization on the open tuples.
The defining prime is the homogeneous part of the kernel of substitution
into the polynomial ring, before specializing at any rational point. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

variable {n : ℕ}

theorem exists_openTuple_eval_ne_zero [NeZero n] (hn : 2 ≤ n)
    {f : MvPolynomial (Fin n) ℚ} (hf : f ≠ 0) :
    ∃ x : Fin n → ℚ, OpenTuple x ∧ eval x f ≠ 0 := by
  let j : Fin n := ⟨1, by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]
  let g : MvPolynomial (Fin n) ℚ := ∏ i, X i * (X i - 1)
  have hg : g ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    refine mul_ne_zero (X_ne_zero _) (sub_ne_zero.mpr ?_)
    intro h
    have he := congrArg (eval (fun _ => (0 : ℚ))) h
    simp at he
  have hd : (X j - X 0 : MvPolynomial (Fin n) ℚ) ≠ 0 :=
    sub_ne_zero.mpr fun h => hj (X_injective h)
  by_contra! he
  apply mul_ne_zero (mul_ne_zero hg hd) hf
  apply MvPolynomial.funext
  intro x
  rw [map_zero, map_mul, map_mul, map_sub, eval_X, eval_X]
  by_cases hz : eval x g * (x j - x 0) = 0
  · rw [hz, zero_mul]
  have ha := left_ne_zero_of_mul hz
  unfold g at ha
  rw [map_prod] at ha
  have ho : OpenTuple x := by
    refine ⟨fun i => ?_,j,0,sub_ne_zero.mp (right_ne_zero_of_mul hz)⟩
    have hi := Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ _)
    rw [map_mul, map_sub, eval_X, map_one] at hi
    exact ⟨left_ne_zero_of_mul hi, sub_ne_zero.mp (right_ne_zero_of_mul hi)⟩
  rw [he x ho, mul_zero]

namespace Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type}

abbrev Ambient (ι : Type) := ProjectiveSpectrum (homogeneousSubmodule ι ℚ)

/-- The homogeneous prime of a projective point represented by v. -/
def point (v : ι → ℚ) (hv : v ≠ 0) : Ambient ι where
  asHomogeneousIdeal := Ideal.homogeneousCore _ (RingHom.ker (eval v))
  isPrime := (RingHom.ker_isPrime (eval v)).homogeneousCore
  not_irrelevant_le := by
    intro h
    apply hv
    funext i
    have hi := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι ℚ)
      (by decide : 0 < 1) (show X i ∈ homogeneousSubmodule ι ℚ 1 from isHomogeneous_X ℚ i))
    have he := Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval v)) hi
    simpa [RingHom.mem_ker] using he

theorem point_mem_iff (v : ι → ℚ) (hv : v ≠ 0)
    {f : MvPolynomial ι ℚ} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (point v hv).asHomogeneousIdeal ↔ eval v f = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval v)) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ h⟩

variable (F : ι → MvPolynomial (Fin n) ℚ)

def equations : HomogeneousIdeal (homogeneousSubmodule ι ℚ) :=
  Ideal.homogeneousCore _ (RingHom.ker (bind₁ F))

theorem equations_prime : (equations F).toIdeal.IsPrime :=
  (RingHom.ker_isPrime (bind₁ F)).homogeneousCore

def locus : Set (Ambient ι) :=
  ProjectiveSpectrum.zeroLocus _ (equations F : Set (MvPolynomial ι ℚ))

theorem closed : IsClosed (locus F) := ProjectiveSpectrum.isClosed_zeroLocus _ _

def value (x : Fin n → ℚ) : ι → ℚ := fun i => eval x (F i)

theorem eval_subst (x : Fin n → ℚ) (f : MvPolynomial ι ℚ) :
    eval x (bind₁ F f) = eval (value F x) f := by
  unfold value
  simpa only [aeval_eq_eval] using aeval_bind₁ x F f

theorem point_mem_locus (x : Fin n → ℚ) (h : value F x ≠ 0) :
    point (value F x) h ∈ locus F := by
  apply Ideal.homogeneousCore_mono
  intro f hf
  rw [RingHom.mem_ker, ← eval_subst, RingHom.mem_ker.mp hf, map_zero]

def lift (x : Fin n → ℚ) (h : value F x ≠ 0) : locus F :=
  ⟨_,point_mem_locus F x h⟩

/-- Homogeneous basic opens restrict to principal opens of the parameter
space. Keeping the value at an arbitrary point allows a density proof. -/
theorem basic {U : Set (locus F)} (hU : IsOpen U) {q : locus F} (hq : q ∈ U) :
    ∃ (f : MvPolynomial ι ℚ) (d : ℕ), f.IsHomogeneous d ∧
      f ∉ q.val.asHomogeneousIdeal ∧
      ∀ q' : locus F, f ∉ q'.val.asHomogeneousIdeal → q' ∈ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_,⟨g,rfl⟩,hg,hsub⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens (homogeneousSubmodule ι ℚ)
    ).exists_subset_of_mem_open (show q.val ∈ V from hq) hV
  change g ∉ q.val.asHomogeneousIdeal.toIdeal at hg
  rw [mem_iff_homogeneousComponent_mem q.val.asHomogeneousIdeal.isHomogeneous] at hg
  obtain ⟨d,hd⟩ := not_forall.mp hg
  refine ⟨_, d, homogeneousComponent_isHomogeneous d g, hd, fun q' h => hsub ?_⟩
  exact fun he => h ((mem_iff_homogeneousComponent_mem
    q'.val.asHomogeneousIdeal.isHomogeneous g).mp he d)

theorem principal {U : Set (locus F)} (hU : IsOpen U) {x : Fin n → ℚ}
    (h : value F x ≠ 0) (hx : lift F x h ∈ U) :
    ∃ f : MvPolynomial (Fin n) ℚ, eval x f ≠ 0 ∧
      ∀ y (hy : value F y ≠ 0), eval y f ≠ 0 → lift F y hy ∈ U := by
  obtain ⟨f,d,hf,hq,hsub⟩ := basic F hU hx
  refine ⟨bind₁ F f, ?_, fun y hy he => hsub _ ?_⟩
  · rw [eval_subst]
    exact fun he => hq ((point_mem_iff _ h hf).mpr he)
  · rw [eval_subst] at he
    exact fun hz => he ((point_mem_iff _ hy hf).mp hz)

theorem dense [NeZero n] (hn : 2 ≤ n)
    (hv : ∀ x : {x : Fin n → ℚ // OpenTuple x}, value F x.val ≠ 0) :
    DenseRange (fun x : {x : Fin n → ℚ // OpenTuple x} => lift F x.val (hv x)) := by
  intro q
  apply mem_closure_iff.mpr
  intro U hU hq
  obtain ⟨f,d,hf,hq,hsub⟩ := basic F hU hq
  have hne : bind₁ F f ≠ 0 := by
    intro he
    exact hq (q.property (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ he))
  obtain ⟨x,hx,he⟩ := exists_openTuple_eval_ne_zero hn hne
  rw [eval_subst] at he
  exact ⟨lift F x (hv ⟨x,hx⟩), hsub _ (fun hz => he ((point_mem_iff _ (hv ⟨x,hx⟩) hf).mp hz)),
    ⟨⟨x,hx⟩,rfl⟩⟩

end Parametrization
end Conductor.Diagonal
