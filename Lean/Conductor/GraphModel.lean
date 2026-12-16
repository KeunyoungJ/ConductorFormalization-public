module

public import Conductor.ProjectiveClosure
public import Conductor.GraphSections

/-! A single Segre embedding of the product of n projective lines and
four projective spaces of directions. The graph is cut out in Proj by
the homogeneous kernel of substitution at independent variables. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {R : Type} [CommRing R]

abbrev DirectionIndex (n : ℕ) :=
  LineIndex n × LineIndex n × LineIndex n × MinorIndex n

abbrev Index (n : ℕ) := Choice n × DirectionIndex n

/-- Nonzero vectors representing the four target points. Nonvanishing
of the product vector is imposed when constructing a projective point. -/
structure Directions (n : ℕ) (R : Type) where
  zero : LineIndex n → R
  pole : LineIndex n → R
  one : LineIndex n → R
  diagonal : MinorIndex n → R

def Directions.tensor (v : Directions n R) (d : DirectionIndex n) : R :=
  v.zero d.1 * v.pole d.2.1 * v.one d.2.2.1 * v.diagonal d.2.2.2

def directions (x : Fin n → R) : Directions n R :=
  ⟨lines x x, lines x (fun _ => 1), lines x (fun i => x i - 1), minors x⟩

def segre (a b : Fin n → R) (v : Directions n R) (k : Index n) : R :=
  (∏ i, if k.1 i then a i else b i) * v.tensor k.2

def affine (x : Fin n → R) : Index n → R :=
  segre x (fun _ => 1) (directions x)

def parametrization (n : ℕ) : Index n → MvPolynomial (Fin n) ℚ := affine X

theorem value_eq (x : Fin n → ℚ) :
    Parametrization.value (parametrization n) x = affine x := by
  funext k
  simp only [Parametrization.value, parametrization, affine, segre, directions,
    Directions.tensor, lines, minors, sections, map_prod, map_mul, map_sub, apply_ite
      (eval x), eval_X, map_one]

/-- The closed model in the projective spectrum. -/
abbrev Model (n : ℕ) := ↥(Parametrization.locus (parametrization n))

theorem equations_prime (n : ℕ) :
    (Parametrization.equations (parametrization n)).toIdeal.IsPrime :=
  Parametrization.equations_prime _

theorem closed (n : ℕ) : IsClosed (Parametrization.locus (parametrization n)) :=
  Parametrization.closed _

/-- Rational representatives, including the points over the base loci.
None denotes [1:0]. Allowing multiple frames of a direction keeps
the choice of integral reduction independent of a normalization. -/
structure Frame (n : ℕ) where
  base : Fin n → Option ℚ
  dirs : Directions n ℚ

def Frame.vector (p : Frame n) : Index n → ℚ :=
  segre (fun i => (p.base i).getD 1)
    (fun i => if (p.base i).isSome then 1 else 0) p.dirs

structure Rational (n : ℕ) extends Frame n where
  nz : toFrame.vector ≠ 0
  mem : Parametrization.point toFrame.vector nz ∈ Parametrization.locus (parametrization n)

def Rational.point (p : Rational n) : Model n := ⟨_,p.mem⟩

def frame (x : Fin n → ℚ) : Frame n := ⟨fun i => some (x i), directions x⟩

theorem frame_vector (x : Fin n → ℚ) :
    (frame x).vector = Parametrization.value (parametrization n) x := by
  rw [value_eq]
  rfl

variable [NeZero n]

theorem value_ne_zero (x : {x : Fin n → ℚ // OpenTuple x}) :
    Parametrization.value (parametrization n) x.val ≠ 0 := by
  obtain ⟨i,j,hij⟩ := x.property.2
  let c : Choice n := fun _ => false
  intro h
  have he := congrFun h (c,(0,c),(0,c),(0,c),((i,j),c))
  rw [value_eq] at he
  simp [affine,segre,directions,Directions.tensor,lines,minors,sections,c,
    (x.property.1 0).1,sub_ne_zero.mpr (x.property.1 0).2,sub_ne_zero.mpr hij] at he

def lift (x : {x : Fin n → ℚ // OpenTuple x}) : Rational n where
  toFrame := frame x.val
  nz := by rw [frame_vector]; exact value_ne_zero x
  mem := by
    simp only [frame_vector]
    exact Parametrization.point_mem_locus _ _ (value_ne_zero x)

theorem lift_point (x : {x : Fin n → ℚ // OpenTuple x}) :
    (lift x).point = Parametrization.lift (parametrization n) x.val (value_ne_zero x) := by
  apply Subtype.ext
  change Parametrization.point (frame x.val).vector (lift x).nz = _
  simp only [frame_vector]
  rfl

theorem dense (hn : 2 ≤ n) :
    DenseRange (fun x : {x : Fin n → ℚ // OpenTuple x} => (lift x).point) := by
  simp only [lift_point]
  exact Parametrization.dense _ hn value_ne_zero

theorem principal (U : Set (Model n)) (hU : IsOpen U)
    (x : {x : Fin n → ℚ // OpenTuple x}) (hx : (lift x).point ∈ U) :
    ∃ f : MvPolynomial (Fin n) ℚ, eval x.val f ≠ 0 ∧
      ∀ y : {x : Fin n → ℚ // OpenTuple x}, eval y.val f ≠ 0 → (lift y).point ∈ U := by
  rw [lift_point] at hx
  obtain ⟨f,hf,hm⟩ := Parametrization.principal _ hU _ hx
  refine ⟨f,hf,fun y hy => ?_⟩
  rw [lift_point]
  exact hm _ (value_ne_zero y) hy

end Conductor.Diagonal.Graph
