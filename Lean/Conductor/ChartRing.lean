module

public import Conductor.GraphChart
public import Conductor.GraphReduction
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normalized homogeneous equations of the graph give a polynomial
algebra on every common-pivot chart. The calculation works on the
full chart, including the fibers over z = 0, z = 1 and r = 0. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Parametrization

variable {n : ℕ} {ι : Type}

/-- A homogeneous ideal can be compared degree by degree. -/
theorem equations_ext (F G : ι → MvPolynomial (Fin n) ℚ)
    (h : ∀ (g : MvPolynomial ι ℚ) (d : ℕ), g.IsHomogeneous d →
      (bind₁ F g = 0 ↔ bind₁ G g = 0)) :
    equations F = equations G := by
  have aux (U : ι → MvPolynomial (Fin n) ℚ) (f : MvPolynomial ι ℚ) :
      f ∈ (equations U).toIdeal ↔ ∀ d, bind₁ U (homogeneousComponent d f) = 0 := by
    rw [mem_iff_homogeneousComponent_mem (equations U).isHomogeneous]
    exact forall_congr' fun d =>
      ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ U)) h,
       fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem
         ⟨d,homogeneousComponent_mem d f⟩ h⟩
  apply HomogeneousIdeal.ext
  ext f
  rw [aux,aux]
  exact forall_congr' fun d => h _ d (homogeneousComponent_isHomogeneous d f)

/-- Ordinary dehomogenization at a coordinate equal to one. -/
theorem chart_kernel (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k = 1) :
    RingHom.ker (bind₁ F) = (equations F).toIdeal ⊔ Ideal.span {X k - 1} := by
  let J := (equations F).toIdeal ⊔ Ideal.span {X k - 1}
  apply le_antisymm
  · intro f hf
    let g := ∑ d ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent d f * X k ^ (f.totalDegree - d)
    have hg : g.IsHomogeneous f.totalDegree := by
      refine IsHomogeneous.sum _ _ _ fun d hd => ?_
      have h := (homogeneousComponent_isHomogeneous d f).mul
        (isHomogeneous_X_pow k (f.totalDegree - d))
      rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hd))] at h
    have he {S : Type} [CommRing S] (φ : MvPolynomial ι ℚ →+* S) (hφ : φ (X k) = 1) :
        φ g = φ f := by
      unfold g
      simp only [map_sum,map_mul,map_pow,hφ,one_pow,mul_one]
      rw [← map_sum, sum_homogeneousComponent]
    have hgJ : g ∈ J := by
      apply (show (equations F).toIdeal ≤ J from le_sup_left)
      apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem (I := RingHom.ker (bind₁ F)) ⟨_,hg⟩
      exact (he (bind₁ F).toRingHom (by simpa using hk)).trans (RingHom.mem_ker.mp hf)
    have hkJ : Ideal.Quotient.mk J (X k) = 1 := by
      rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
      exact (show Ideal.span {X k - 1} ≤ J from le_sup_right) (Ideal.subset_span rfl)
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((he _ hkJ).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hgJ))
  · apply sup_le (Ideal.toIdeal_homogeneousCore_le _ _)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,map_sub,bind₁_X_right,hk,map_one,sub_self]

end Parametrization

namespace Graph.Pivot

variable {n : ℕ} (p : Pivot n)

def coordinates : Index n → MvPolynomial (Fin n) ℚ := p.chart X

theorem value_coordinates (t : Fin n → ℚ) :
    Parametrization.value p.coordinates t = p.chart t := by
  funext k
  simp only [Parametrization.value,coordinates,chart,segre,Directions.tensor,lines,sections,
    down,w,u,e,map_prod,map_mul,map_sub,map_add,apply_ite (eval t),eval_X,map_one,map_zero]

theorem coordinates_surjective : Function.Surjective (bind₁ p.coordinates) := by
  intro f
  refine ⟨bind₁ p.recover f,?_⟩
  rw [bind₁_bind₁]
  have he : (fun i => bind₁ p.coordinates (p.recover i)) = X := by
    funext i
    apply MvPolynomial.funext
    intro t
    rw [Parametrization.eval_subst, value_coordinates, recover_chart, eval_X]
  rw [he,bind₁_X_left]
  rfl

private theorem vanish_off {g f : MvPolynomial (Fin n) ℚ}
    (hg : g ≠ 0) (h : ∀ x, eval x g ≠ 0 → eval x f = 0) : f = 0 := by
  apply (mul_eq_zero.mp (show g * f = 0 from ?_)).resolve_left hg
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero]
  by_cases he : eval x g = 0
  · rw [he,zero_mul]
  · rw [h x he,mul_zero]

/-- The original and polynomial parametrizations have exactly the same
homogeneous kernel, by polynomial identity over the infinite field Q. -/
theorem same_equations :
    Parametrization.equations (parametrization n) = Parametrization.equations p.coordinates := by
  apply Parametrization.equations_ext
  intro g d hd
  have hone : (X p.i - 1 : MvPolynomial (Fin n) ℚ) ≠ 0 := by
    intro h
    have he := congrArg (eval (fun _ => (0 : ℚ))) h
    simp at he
  constructor
  · intro hf
    have hn : (p.scale X : MvPolynomial (Fin n) ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ hone)) (X_ne_zero _)
    apply vanish_off hn
    intro t ht
    have hval := congrArg (eval (p.down t)) hf
    rw [Parametrization.eval_subst, value_eq, affine_down,eval_scale hd,map_zero] at hval
    rw [Parametrization.eval_subst,value_coordinates]
    have hs : p.scale t ≠ 0 := by simpa [scale] using ht
    exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero d hs)
  · intro hg
    have hn : (X p.j - X p.i : MvPolynomial (Fin n) ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h => p.ne (X_injective h.symm)
    apply vanish_off (mul_ne_zero (mul_ne_zero (X_ne_zero p.i) hone) hn)
    intro x hx
    simp only [map_mul,map_sub,eval_X,map_one,mul_ne_zero_iff,sub_ne_zero] at hx
    have hv := congrArg (eval (p.inverse x)) hg
    rw [Parametrization.eval_subst,value_coordinates,map_zero] at hv
    rw [Parametrization.eval_subst,value_eq,← p.down_inverse x hx.1.1 hx.1.2 hx.2,
      affine_down,eval_scale hd,hv,mul_zero]

def chartIdeal : Ideal (MvPolynomial (Index n) ℚ) :=
  (Parametrization.equations (parametrization n)).toIdeal ⊔ Ideal.span {X p.pivot - 1}

theorem chartIdeal_eq : p.chartIdeal = RingHom.ker (bind₁ p.coordinates) := by
  rw [chartIdeal,p.same_equations,Parametrization.chart_kernel p.coordinates p.pivot (p.chart_pivot X)]

def chartEquiv :
    (MvPolynomial (Index n) ℚ ⧸ p.chartIdeal) ≃ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  (Ideal.quotientEquivAlgOfEq ℚ p.chartIdeal_eq).trans
    (Ideal.quotientKerAlgEquivOfSurjective p.coordinates_surjective)

end Graph.Pivot
end Conductor.Diagonal
