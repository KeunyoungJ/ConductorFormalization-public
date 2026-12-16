module

public import Conductor.GraphCover
public import Conductor.ProjectiveFunctionChart
import Mathlib.Algebra.MvPolynomial.Funext

/-! A base chart of the product of projective lines may normalize either
coordinate independently at each index. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {R : Type} [CommRing R]

def mixedNumerator (β : Choice n) (t : Fin n → R) (i : Fin n) : R :=
  if β i then 1 else t i

def mixedDenominator (β : Choice n) (t : Fin n → R) (i : Fin n) : R :=
  if β i then t i else 1

def mixedVector (β : Choice n) (t : Fin n → R) : Index n → R :=
  let a := mixedNumerator β t
  let b := mixedDenominator β t
  segre a b (rawDirections a b)

def mixedPolynomial (β : Choice n) : Index n → MvPolynomial (Fin n) ℚ := mixedVector β X

def mixedInput (β : Choice n) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  if β i then (x i)⁻¹ else x i

theorem mixedInput_inv (β : Choice n) (x : Fin n → ℚ) :
    mixedInput β (mixedInput β x) = x := by
  funext i
  unfold mixedInput
  cases β i <;> simp

theorem mixedInput_ne_zero (β : Choice n) (x : Fin n → ℚ) (hx : ∀ i, x i ≠ 0) (i : Fin n) :
    mixedInput β x i ≠ 0 := by
  unfold mixedInput
  cases β i <;> simp [hx i]

theorem mixed_value (β : Choice n) (x : Fin n → ℚ) :
    value (mixedPolynomial β) x = mixedVector β x := by
  funext i
  simp only [value,mixedPolynomial,mixedVector,segre,Directions.tensor,rawDirections,padding,
    mixedNumerator,mixedDenominator,map_prod,map_mul,map_sub,apply_ite (eval x),eval_X,map_one]

theorem mixedVector_of_affine (β : Choice n) (x : Fin n → ℚ) (hx : ∀ i, x i ≠ 0) (k : Index n) :
    mixedVector β (mixedInput β x) k =
      (∏ i, if β i then (x i)⁻¹ else 1)^5 * affine x k := by
  let u (i : Fin n) := if β i then (x i)⁻¹ else 1
  have ha : mixedNumerator β (mixedInput β x) = u * x := by
    funext i
    simp only [mixedNumerator,mixedInput,u,Pi.mul_apply]
    cases β i <;> simp [hx i]
  have hb : mixedDenominator β (mixedInput β x) = u * (fun _ => 1) := by
    funext i
    simp only [mixedDenominator,mixedInput,u,Pi.mul_apply]
    cases β i <;> simp
  rw [mixedVector,ha,hb,segre_raw_scale,rawDirections_affine]
  rfl

private theorem equiv_mixed_homogeneous_kernel (β : Choice n) (f : MvPolynomial (Index n) ℚ)
    {d : ℕ} (hf : f.IsHomogeneous d) :
    bind₁ (mixedPolynomial β) f = 0 ↔ bind₁ (parametrization n) f = 0 := by
  have h (F : Index n → MvPolynomial (Fin n) ℚ) :
      bind₁ F f = 0 ↔ ∀ x : Fin n → ℚ, (∀ i, x i ≠ 0) → eval (value F x) f = 0 := by
    constructor
    · intro hz x _
      rw [← eval_subst,hz,map_zero]
    · intro hz
      let G : MvPolynomial (Fin n) ℚ := ∏ i, X i
      have hG : G ≠ 0 := prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
      refine (mul_eq_zero.mp ?_).resolve_left hG
      apply MvPolynomial.funext
      intro x
      rw [map_mul,map_zero,eval_subst]
      by_cases hx : ∀ i, x i ≠ 0
      · rw [hz x hx,mul_zero]
      · obtain ⟨i,hi⟩ := not_forall.mp hx
        have he : eval x G = 0 := by
          simp only [G,map_prod,eval_X]
          exact prod_eq_zero (mem_univ i) (not_ne_iff.mp hi)
        rw [he,zero_mul]
  rw [h,h]
  have hs (x : Fin n → ℚ) (hx : ∀ i, x i ≠ 0) :
      eval (value (mixedPolynomial β) (mixedInput β x)) f =
        ((∏ i, if β i then (x i)⁻¹ else 1)^5)^d * eval (value (parametrization n) x) f := by
    rw [mixed_value,value_eq,show mixedVector β (mixedInput β x) =
        (∏ i, if β i then (x i)⁻¹ else 1)^5 • affine x from
      funext (mixedVector_of_affine β x hx),Graph.eval_scale hf]
  refine ⟨fun he x hx => ?_,fun he t ht => ?_⟩
  · have hzero := he _ (mixedInput_ne_zero β x hx)
    rw [hs x hx] at hzero
    refine (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (pow_ne_zero _ (prod_ne_zero_iff.mpr ?_)))
    intro i _
    split <;> simp [hx i]
  · have hzero := hs (mixedInput β t) (mixedInput_ne_zero β t ht)
    rw [mixedInput_inv,he _ (mixedInput_ne_zero β t ht),mul_zero] at hzero
    exact hzero

theorem mixed_equations (β : Choice n) :
    equations (mixedPolynomial β) = equations (parametrization n) := by
  ext f
  rw [mem_iff_homogeneousComponent_mem (equations (mixedPolynomial β)).isHomogeneous,
    mem_iff_homogeneousComponent_mem (equations (parametrization n)).isHomogeneous]
  apply forall_congr'
  intro d
  let g := homogeneousComponent d f
  have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have h (F : Index n → MvPolynomial (Fin n) ℚ) : g ∈ equations F ↔ bind₁ F g = 0 :=
    ⟨fun hmem => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ F)) hmem,
      fun he => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ he⟩
  change g ∈ equations (mixedPolynomial β) ↔ g ∈ equations (parametrization n)
  rw [h,h,equiv_mixed_homogeneous_kernel β g hg]

/-- A single coordinate change in the base tensor reads the free affine
parameter after normalizing the chosen base pivot. -/
theorem mixed_base_coordinate (k : Index n) (t : Fin n → R) (i : Fin n) :
    mixedVector k.1 t (substitute k (.inl i) (!k.1 i)) = t i * mixedVector k.1 t k := by
  let a := mixedNumerator k.1 t
  let b := mixedDenominator k.1 t
  let v := factorValue a b (rawDirections a b)
  have he (l : Index n) : mixedVector k.1 t l = ∏ j, v j (pack l j) := by
    change segre a b (rawDirections a b) l = _
    simpa only [unpack_pack] using segre_factor a b (rawDirections a b) (pack l)
  simp only [he,substitute,pack_unpack]
  rw [← mul_prod_erase _ (fun j => v j (Function.update (pack k) (.inl i) (!k.1 i) j)) (mem_univ _),
    ← mul_prod_erase _ (fun j => v j (pack k j)) (mem_univ (.inl i)),Function.update_self]
  have hr : (∏ j ∈ univ.erase (.inl i), v j (Function.update (pack k) (.inl i) (!k.1 i) j)) =
      ∏ j ∈ univ.erase (.inl i), v j (pack k j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hr]
  have hfree : v (.inl i) (!k.1 i) = t i := by
    change (if !k.1 i then a i else b i) = t i
    simp only [a,b,mixedNumerator,mixedDenominator]
    generalize k.1 i = c
    cases c <;> rfl
  have hpivot : v (.inl i) (pack k (.inl i)) = 1 := by
    change (if k.1 i then a i else b i) = 1
    simp only [a,b,mixedNumerator,mixedDenominator]
    generalize k.1 i = c
    cases c <;> rfl
  rw [hfree,hpivot,one_mul]

end Conductor.Diagonal.Graph
