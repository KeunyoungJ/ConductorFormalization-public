module

public import Conductor.GraphFiniteCover
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-! Simultaneous inversion of the base coordinates exchanges the marked
centers 0 and infinity and preserves the projective graph. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def flipChoice (c : Choice n) : Choice n := fun i => !c i

def flipLine (l : LineIndex n) : LineIndex n := (l.1,flipChoice l.2)

def flipMinor (l : MinorIndex n) : MinorIndex n := (l.1,flipChoice l.2)

def reciprocal (k : Index n) : Index n :=
  (flipChoice k.1,flipLine k.2.2.1,flipLine k.2.1,flipLine k.2.2.2.1,flipMinor k.2.2.2.2)

@[simp] theorem reciprocal_reciprocal (k : Index n) : reciprocal (reciprocal k) = k := by
  have h (c : Choice n) : flipChoice (flipChoice c) = c := funext fun i => Bool.not_not _
  simp [reciprocal,flipLine,flipMinor,h]

variable {R : Type} [CommRing R]

omit [CommRing R] in
private theorem flip_ite (a b : R) (c : Bool) :
    (if !c then b else a) = (if c then a else b) := by cases c <;> rfl

theorem padding_flip (a b : Fin n → R) (s : Finset (Fin n)) (c : Choice n) :
    padding b a s (flipChoice c) = padding a b s c := by
  apply prod_congr rfl
  intro i _
  unfold flipChoice
  cases c i <;> rfl

theorem segre_raw_reciprocal (a b : Fin n → R) (k : Index n) :
    segre b a (rawDirections b a) (reciprocal k) = segre a b (rawDirections a b) k := by
  simp only [segre,Directions.tensor,rawDirections,reciprocal,flipLine,flipMinor,padding_flip]
  congr 1
  · apply prod_congr rfl
    intro i _
    exact flip_ite (a i) (b i) (k.1 i)
  · ring

theorem segre_raw_scale (a b u : Fin n → R) (k : Index n) :
    segre (u * a) (u * b) (rawDirections (u * a) (u * b)) k =
      (∏ i, u i)^5 * segre a b (rawDirections a b) k := by
  simp only [segre,Directions.tensor]
  have hb : (∏ i, if k.1 i then (u * a) i else (u * b) i) =
      (∏ i, u i) * (∏ i, if k.1 i then a i else b i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases k.1 i <;> rfl
  rw [hb, show (rawDirections (u * a) (u * b)).zero k.2.1 = _ from
      rawDirections_scale a b u .zero k.2.1,
    show (rawDirections (u * a) (u * b)).pole k.2.2.1 = _ from
      rawDirections_scale a b u .pole k.2.2.1,
    show (rawDirections (u * a) (u * b)).one k.2.2.2.1 = _ from
      rawDirections_scale a b u .one k.2.2.2.1,
    show (rawDirections (u * a) (u * b)).diagonal k.2.2.2.2 = _ from
      rawDirections_scale a b u .diagonal k.2.2.2.2]
  simp only [selectDirection,factorValue]
  ring

theorem affine_reciprocal (x : Fin n → ℚ) (hx : ∀ i, x i ≠ 0) :
    affine (fun i => (x i)⁻¹) ∘ reciprocal = (∏ i, (x i)⁻¹)^5 • affine x := by
  funext k
  let u (i : Fin n) := (x i)⁻¹
  have h₁ : u * x = fun _ => 1 := funext fun i => inv_mul_cancel₀ (hx i)
  have h₂ : u * (fun _ => (1 : ℚ)) = u := funext fun i => mul_one _
  simp only [Function.comp_apply,affine,Pi.smul_apply,smul_eq_mul,← rawDirections_affine]
  rw [← segre_raw_reciprocal u (fun _ => 1) (reciprocal k),reciprocal_reciprocal]
  simpa only [h₁,h₂] using segre_raw_scale x (fun _ => (1 : ℚ)) u k

theorem reciprocal_preserves_equations {f : MvPolynomial (Index n) ℚ}
    (hf : f ∈ equations (parametrization n)) :
    rename reciprocal f ∈ equations (parametrization n) := by
  apply (mem_iff_homogeneousComponent_mem (equations (parametrization n)).isHomogeneous _).mpr
  intro d
  rw [← rename_homogeneousComponent]
  let g := homogeneousComponent d f
  have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hker : bind₁ (parametrization n) g = 0 := Ideal.toIdeal_homogeneousCore_le _
    (RingHom.ker (bind₁ (parametrization n)))
    ((mem_iff_homogeneousComponent_mem (equations (parametrization n)).isHomogeneous f).mp hf d)
  apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hg.rename_isHomogeneous⟩
  change bind₁ (parametrization n) (rename reciprocal g) = 0
  let p : MvPolynomial (Fin n) ℚ := ∏ i, X i
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  refine (mul_eq_zero.mp ?_).resolve_left hp
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero, eval_subst,value_eq,eval_rename]
  by_cases hx : ∀ i, x i ≠ 0
  · let y (i : Fin n) := (x i)⁻¹
    have hrec := affine_reciprocal y (fun i => inv_ne_zero (hx i))
    have hy : (fun i => (y i)⁻¹) = x := funext fun i => inv_inv _
    rw [hy] at hrec
    rw [hrec,Graph.eval_scale hg,← value_eq,← eval_subst,hker,map_zero,mul_zero,mul_zero]
  · obtain ⟨i,hi⟩ := not_forall.mp hx
    have he : eval x p = 0 := by
      simp only [p,map_prod,eval_X]
      exact prod_eq_zero (mem_univ i) (not_ne_iff.mp hi)
    rw [he,zero_mul]

def reciprocalGraded (n : ℕ) :
    homogeneousSubmodule (Index n) ℚ →+*ᵍ homogeneousSubmodule (Index n) ℚ where
  toRingHom := (rename reciprocal).toRingHom
  map_mem := (fun h => h.rename_isHomogeneous)

@[simp] theorem reciprocalGraded_X (k : Index n) :
    reciprocalGraded n (X k) = X (reciprocal k) := rename_X _ _

theorem reciprocalGraded_sq (f : MvPolynomial (Index n) ℚ) :
    reciprocalGraded n (reciprocalGraded n f) = f := by
  change rename reciprocal (rename reciprocal f) = f
  rw [rename_rename, show reciprocal ∘ reciprocal = id from funext reciprocal_reciprocal,
    rename_id_apply]

theorem reciprocalGraded_irrelevant (n : ℕ) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule (Index n) ℚ) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Index n) ℚ)).map (reciprocalGraded n) := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Index n) ℚ)).toIdeal ≤ _
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  simp only [Set.iUnion_subset_iff]
  intro d hd f hf
  rw [← reciprocalGraded_sq f]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((reciprocalGraded n).map_mem hf)

def reciprocalPoint (q : Model n) : Model n :=
  ⟨AlgebraicGeometry.ProjectiveSpectrum.comapFun (reciprocalGraded n) (reciprocalGraded_irrelevant n) q.val,
    fun _ hf => q.property (reciprocal_preserves_equations hf)⟩

theorem reciprocalPoint_mem_X_iff (q : Model n) (k : Index n) :
    X k ∈ (reciprocalPoint q).val.asHomogeneousIdeal ↔
      X (reciprocal k) ∈ q.val.asHomogeneousIdeal := by
  change reciprocalGraded n (X k) ∈ q.val.asHomogeneousIdeal ↔ _
  rw [reciprocalGraded_X]

theorem reciprocal_substitute_base (k : Index n) (i : Fin n) (c : Bool) :
    reciprocal (substitute k (.inl i) c) =
      substitute (reciprocal k) (.inl i) (!c) := by
  unfold substitute reciprocal unpack
  congr 1
  · funext j
    by_cases h : j = i
    · subst j
      simp [flipChoice]
    · simp [flipChoice,Function.update_of_ne h,pack]

/-- All graph points with every base denominator zero lie in one of the
reciprocal basic opens of the common-pivot family. -/
theorem exists_reciprocal_pivot_of_infinity_diagonal [NeZero n]
    (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (h : ∀ i : Fin n, factorAt q k (.inl i) false = 0) :
    ∃ p : Pivot n, X (reciprocal p.pivot) ∉ q.val.asHomogeneousIdeal := by
  have hb (i : Fin n) : k.1 i = true := by
    by_contra hi
    have he := factorAt_pivot q hk (.inl i)
    rw [show pack k (.inl i) = false from Bool.eq_false_iff.mpr hi,h i] at he
    exact zero_ne_one he
  let q' := reciprocalPoint q
  let l := reciprocal k
  have hl : X l ∉ q'.val.asHomogeneousIdeal := by
    rw [reciprocalPoint_mem_X_iff,reciprocal_reciprocal]
    exact hk
  have hlbase : l.1 = Pivot.blank n := by
    funext i
    change (!k.1 i) = false
    rw [hb]
    rfl
  have hz (i : Fin n) : slicesAt q' l (numeratorSlice i) = 0 := by
    change coordinatesAt q'.val l (substitute l (.inl i) true) = 0
    by_contra hc
    apply (coordinatesAt_ne_zero q'.val hl _).mp hc
    rw [reciprocalPoint_mem_X_iff,reciprocal_substitute_base,reciprocal_reciprocal]
    exact not_not.mp (mt (coordinatesAt_ne_zero q.val hk _).mpr (not_ne_iff.mpr (h i)))
  obtain ⟨p,hp⟩ := exists_common_pivot_of_finite_diagonal q' hl hlbase 0 hz
  exact ⟨p, fun hmem => hp ((reciprocalPoint_mem_X_iff q _).mpr hmem)⟩

namespace Pivot

variable (p : Pivot n)

theorem reciprocal_bind :
    bind₁ (p.coordinates ∘ reciprocal) = (bind₁ p.coordinates).comp (rename reciprocal) := by
  ext k
  simp [bind₁_X_right]

theorem reciprocal_equations :
    equations (parametrization n) = equations (p.coordinates ∘ reciprocal) := by
  ext f
  have h (g : MvPolynomial (Index n) ℚ) :
      rename reciprocal g ∈ equations (parametrization n) ↔
        g ∈ equations (parametrization n) := by
    refine ⟨fun hg => ?_,reciprocal_preserves_equations⟩
    exact reciprocalGraded_sq g ▸ reciprocal_preserves_equations hg
  rw [mem_iff_homogeneousComponent_mem (equations (parametrization n)).isHomogeneous,
    mem_iff_homogeneousComponent_mem (equations (p.coordinates ∘ reciprocal)).isHomogeneous]
  apply forall_congr'
  intro d
  let g := homogeneousComponent d f
  have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hr (F : Index n → MvPolynomial (Fin n) ℚ) (v : MvPolynomial (Index n) ℚ)
      (hv : v.IsHomogeneous d) : v ∈ equations F ↔ bind₁ F v = 0 :=
    ⟨fun hmem => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ F)) hmem,
      fun he => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hv⟩ he⟩
  change g ∈ equations (parametrization n) ↔ g ∈ equations (p.coordinates ∘ reciprocal)
  rw [← h g, p.same_equations, hr _ _ hg.rename_isHomogeneous, hr _ _ hg, reciprocal_bind,
    AlgHom.comp_apply]

def reciprocalChart : AffineParametrization n where
  pivot := reciprocal p.pivot
  coordinates := p.coordinates ∘ reciprocal
  pivot_value := by simp [Pivot.coordinates,p.chart_pivot]
  surjective := by
    intro f
    obtain ⟨g,rfl⟩ := p.coordinates_surjective f
    refine ⟨rename reciprocal g, ?_⟩
    rw [reciprocal_bind,AlgHom.comp_apply]
    exact congrArg (bind₁ p.coordinates) (reciprocalGraded_sq g)
  equations_eq := p.reciprocal_equations

theorem exists_reciprocal_chart_of_infinity_diagonal [NeZero n] (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal) (h : ∀ i : Fin n, factorAt q k (.inl i) false = 0) :
    ∃ p : Pivot n, q ∈ p.reciprocalChart.openChart :=
  exists_reciprocal_pivot_of_infinity_diagonal q hk h

end Pivot

end Conductor.Diagonal.Graph
