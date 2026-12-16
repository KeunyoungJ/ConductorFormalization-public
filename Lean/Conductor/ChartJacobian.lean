module

public import Conductor.ChartRing
public import Conductor.BlowupChart
import Mathlib.Tactic.Ring

/-! Integral Jacobian and logarithmic boundary equation for the graph
charts. Indices i and j may be in any order. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph.Pivot

open MvPolynomial Finset

variable {n : ℕ} (p : Pivot n) {R : Type} [CommRing R]

def residual (t : Fin n → R) : R :=
  ∏ a ∈ univ.erase p.i, p.w t a * p.u t a

def boundaryEquation (t : Fin n → R) : R := t p.i * (t p.i - 1) * p.residual t

theorem total_boundary (t : Fin n → R) :
    ∏ a, p.down t a * (p.down t a - 1) =
      (t p.i * (t p.i - 1)) ^ (n - 1) * p.boundaryEquation t := by
  have h (a : Fin n) : p.down t a * (p.down t a - 1) =
      (t p.i * (t p.i - 1)) * (p.w t a * p.u t a) := by
    rw [down_sub_one,down]
    ring
  have hn : 1 ≤ n := Nat.zero_lt_of_lt p.i.isLt
  simp only [h]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Finset.mul_prod_erase _ (fun a => p.w t a * p.u t a) (mem_univ p.i),
    show p.w t p.i = 1 by simp [w],show p.u t p.i = 1 by simp [u],one_mul,one_mul,
    boundaryEquation,residual,← mul_assoc,← pow_succ,Nat.sub_add_cancel hn]

theorem residual_of_r_zero (t : Fin n → R) (h : t p.j = 0) : p.residual t = 1 := by
  simp [residual,w,u,h]

theorem boundary_of_r_zero (t : Fin n → R) (h : t p.j = 0) :
    p.boundaryEquation t = t p.i * (t p.i - 1) := by
  rw [boundaryEquation,residual_of_r_zero _ _ h,mul_one]

theorem boundary_support [IsDomain R] (t : Fin n → R) :
    marked (p.chart t) ↔ p.boundaryEquation t = 0 := by
  have hn : p.chart t ≠ 0 := by
    intro he
    have h := congrFun he p.pivot
    simp at h
  rw [chart,marked_segre_iff _ _ _ hn]
  have hb : (∏ a, p.down t a * (p.down t a - 1)) = 0 ↔ p.boundaryEquation t = 0 := by
    rw [total_boundary,mul_eq_zero]
    refine or_iff_right_of_imp ?_
    intro h
    exact mul_eq_zero_of_left (eq_zero_of_pow_eq_zero h) _
  rw [← hb, Finset.prod_eq_zero_iff]
  simp only [mem_univ, true_and, one_ne_zero, false_or,mul_eq_zero,sub_eq_zero]

def jacobian : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
  Matrix.of fun a b => pderiv b (p.down X a)

private theorem jacobian_diag :
    p.jacobian.det = ∏ a, p.jacobian a a := by
  rw [Matrix.det_apply, sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    suffices (∏ a, p.jacobian (σ a) a) = 0 by rw [this,smul_zero]
    by_contra hn
    have h (a : Fin n) := Finset.prod_ne_zero_iff.mp hn a (mem_univ _)
    have hfix (a : Fin n) (hi : a ≠ p.i) (hj : a ≠ p.j) : σ a = a := by
      by_contra he
      apply h a
      by_cases h₁ : σ a = p.i
      · simp [jacobian,h₁,down,w,pderiv_X,hi.symm]
      by_cases h₂ : σ a = p.j
      · simp [jacobian,h₂,down,w,pderiv_X,hi.symm,hj.symm]
      simp [jacobian,down,w,e,h₁,h₂,pderiv_X,hi.symm,hj.symm,he]
    have hj : σ p.j = p.j := by
      by_contra he
      have hi : σ p.j ≠ p.i := by
        intro hi
        apply h p.j
        simp [jacobian,hi,down,w,pderiv_X,p.ne]
      exact he (σ.injective (hfix _ hi he))
    apply hσ
    apply Equiv.ext
    intro a
    change σ a = a
    by_cases h₁ : a = p.i
    · subst a
      by_contra he
      have h₂ : σ p.i ≠ p.j := fun h₂ => p.ne (σ.injective (h₂.trans hj.symm))
      exact he (σ.injective (hfix _ he h₂))
    by_cases h₂ : a = p.j
    · exact h₂.symm ▸ hj
    exact hfix _ h₁ h₂
  · simp

theorem jacobian_det :
    p.jacobian.det = (X p.i * (X p.i - 1)) ^ (n - 1) * X p.j ^ (n - 2) := by
  have hi : p.jacobian p.i p.i = 1 := by simp [jacobian,down,w]
  have hj : p.jacobian p.j p.j = X p.i * (X p.i - 1) := by
    simp [jacobian,down,w,pderiv_X,p.ne]
  let s := (univ.erase p.i).erase p.j
  have hj' : p.j ∈ univ.erase p.i := mem_erase.mpr ⟨p.ne.symm,mem_univ _⟩
  have hs : s.card = n - 2 := by
    simp [s,card_erase_of_mem hj',card_erase_of_mem (mem_univ p.i),Nat.sub_sub]
  have ha (a : Fin n) (h : a ∈ s) : p.jacobian a a = X p.i * (X p.i - 1) * X p.j := by
    have hj := (mem_erase.mp h).1
    have hi := (mem_erase.mp (mem_erase.mp h).2).1
    simp [jacobian,down,w,e,hi,hj,pderiv_X,hi.symm,hj.symm,mul_assoc]
  have hn : 2 ≤ n := by
    have hc := Finset.card_pos.mpr ⟨p.j,hj'⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hc
    omega
  rw [jacobian_diag,← Finset.mul_prod_erase _ _ (mem_univ p.i),hi,one_mul,
    ← Finset.mul_prod_erase _ _ hj',hj, Finset.prod_congr (rfl : s = s) ha,prod_const,hs,
    mul_pow,← mul_assoc,← pow_succ',show n - 2 + 1 = n - 1 by omega]

/-- Exact local identity producing the coefficient n-2 in K + D. -/
theorem log_identity :
    p.jacobian.det * p.boundaryEquation X =
      X p.j ^ (n - 2) * ∏ a, p.down X a * (p.down X a - 1) := by
  rw [jacobian_det,total_boundary]
  ring

theorem boundary_factorization (t : Fin n → R) :
    p.boundaryEquation t =
      (t p.i * ∏ a ∈ univ.erase p.i, p.w t a) *
      ((t p.i - 1) * ∏ a ∈ univ.erase p.i, p.u t a) := by
  rw [boundaryEquation,residual,prod_mul_distrib]
  ring

theorem oneFactors_at_zero (t : Fin n → R) (h : t p.i = 0) :
    (t p.i - 1) * ∏ a ∈ univ.erase p.i, p.u t a = -1 := by
  simp [u,h]

theorem zeroFactors_at_one (t : Fin n → R) (h : t p.i = 1) :
    t p.i * ∏ a ∈ univ.erase p.i, p.w t a = 1 := by
  simp [w,h]

section BoundaryParameters

variable {K : Type} [Field K]

/-- Keep the common base coordinate z and replace the remaining
parameters by the factors of the boundary at the marked center. -/
def boundaryParameters (g : K → K) (t : Fin n → K) (a : Fin n) : K :=
  if a = p.i then t p.i else 1 + g (t p.i) * t p.j * p.e t a

def inverseBoundaryParameters (g : K → K) (s : Fin n → K) (a : Fin n) : K :=
  if a = p.i then s p.i
  else if a = p.j then (s p.j - 1) / g (s p.i)
  else (s a - 1) / (s p.j - 1)

theorem inverseBoundaryParameters_apply (g : K → K) (t : Fin n → K)
    (hg : g (t p.i) ≠ 0) (hr : t p.j ≠ 0) :
    p.inverseBoundaryParameters g (p.boundaryParameters g t) = t := by
  funext a
  by_cases hi : a = p.i
  · subst a
    simp [inverseBoundaryParameters,boundaryParameters]
  by_cases hj : a = p.j
  · subst a
    simp [inverseBoundaryParameters,boundaryParameters,p.ne.symm,hg]
  · simp [inverseBoundaryParameters,boundaryParameters,e,hi,hj,p.ne.symm]
    rw [mul_comm (g (t p.i) * t p.j), mul_div_cancel_right₀ _ (mul_ne_zero hg hr)]

theorem boundaryParameters_inverse (g : K → K) (s : Fin n → K)
    (hg : g (s p.i) ≠ 0) (hs : s p.j ≠ 1) :
    p.boundaryParameters g (p.inverseBoundaryParameters g s) = s := by
  funext a
  by_cases hi : a = p.i
  · subst a
    simp [inverseBoundaryParameters,boundaryParameters]
  by_cases hj : a = p.j
  · subst a
    simp only [boundaryParameters,p.ne.symm,↓reduceIte,e_j,inverseBoundaryParameters,mul_one]
    rw [mul_div_cancel₀ _ hg]
    ring
  · simp only [boundaryParameters,hi,↓reduceIte,e,hj,inverseBoundaryParameters,p.ne.symm]
    have he : s p.j - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [mul_div_cancel₀ _ hg, mul_div_cancel₀ _ he]
    ring

end BoundaryParameters

end Conductor.Diagonal.Graph.Pivot
