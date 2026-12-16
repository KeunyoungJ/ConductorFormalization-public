module

public import Conductor.GraphBoundary
import Mathlib.Tactic.Ring

/-! Reduction of a rational point of the Segre model. We first make the
whole tensor primitive. The reduced tensor still satisfies the integral
equations and detects the marked base coordinates, even at primes where
the original formulas for the directions have common factors. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type} [Fintype ι] {n : ℕ}

structure PrimitiveRep (v : ι → ℚ) where
  z : ι → ℤ
  primitive : univ.gcd z = 1
  scale : ℚ
  nonzero : scale ≠ 0
  represents : ((↑) : ℤ → ℚ) ∘ z = scale • v

theorem primitiveRep_exists (v : ι → ℚ) (hv : v ≠ 0) : Nonempty (PrimitiveRep v) := by
  classical
  let D := ∏ i, ((v i).den : ℚ)
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (v i).den_nz
  let t (i : ι) : ℤ := (v i).num * ∏ j ∈ univ.erase i, ((v j).den : ℤ)
  have ht (i : ι) : (t i : ℚ) = D * v i := by
    unfold t D
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    simp only [Int.cast_mul,Int.cast_prod,Int.cast_natCast]
    rw [mul_right_comm, Rat.den_mul_eq_num]
  let g := univ.gcd fun i => (t i).natAbs
  have hg : 0 < g := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    refine Nat.pos_of_ne_zero (gcd_ne_zero_iff.mpr ⟨i,mem_univ _,Int.natAbs_ne_zero.mpr ?_⟩)
    intro he
    exact mul_ne_zero hd hi ((ht i).symm.trans (by simp [he]))
  obtain ⟨z,hz,he⟩ := exists_primitive_vector t rfl hg
  have hg' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  refine ⟨z,hz,D/g,div_ne_zero hd hg',?_⟩
  funext i
  change (z i : ℚ) = D / g * v i
  rw [div_mul_eq_mul_div,eq_div_iff hg',← ht,he, Int.cast_mul, Int.cast_natCast,mul_comm]

variable {v : ι → ℚ}

def PrimitiveRep.modP (r : PrimitiveRep v) (p : ℕ) : ι → ZMod p :=
  (Int.castRingHom (ZMod p)) ∘ r.z

theorem PrimitiveRep.modP_ne_zero (r : PrimitiveRep v) {p : ℕ} (hp : p.Prime) :
    r.modP p ≠ 0 := by
  intro he
  have hd : (p : ℤ) ∣ univ.gcd r.z :=
    Finset.dvd_gcd fun i _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he i)
  rw [r.primitive] at hd
  exact hp.not_dvd_one (by exact_mod_cast hd)

omit [Fintype ι] in
theorem eval_scale {K : Type} [CommRing K] {f : MvPolynomial ι K} {d : ℕ}
    (hf : f.IsHomogeneous d) (a : K) (v : ι → K) : eval (a • v) f = a ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support hm]
  ring

/-- Integral equations of the closure are taken by contraction from Q. -/
def integralEquation (f : MvPolynomial (Index n) ℤ) : Prop :=
  MvPolynomial.map (Int.castRingHom ℚ) f ∈ Parametrization.equations (parametrization n)

theorem integral_eval_zero (P : Rational n) (r : PrimitiveRep P.vector)
    (f : MvPolynomial (Index n) ℤ) (hf : integralEquation f) : eval r.z f = 0 := by
    apply (Int.cast_injective (α := ℚ))
    change Int.castRingHom ℚ (eval r.z f) = _
    rw [eval₂_comp, ← eval_map]
    let g := MvPolynomial.map (Int.castRingHom ℚ) f
    change eval (((↑) : ℤ → ℚ) ∘ r.z) g = ((0 : ℤ) : ℚ)
    rw [r.represents,Int.cast_zero]
    have hmem : g ∈ (Parametrization.point P.vector P.nz).asHomogeneousIdeal.toIdeal :=
      P.mem hf
    have hc := (mem_iff_homogeneousComponent_mem
      (Parametrization.point P.vector P.nz).asHomogeneousIdeal.isHomogeneous g).mp hmem
    rw [← sum_homogeneousComponent g, map_sum]
    refine sum_eq_zero fun d _ => ?_
    have hd := homogeneousComponent_isHomogeneous d g
    rw [eval_scale hd, (Parametrization.point_mem_iff _ P.nz hd).mp (hc d), mul_zero]
theorem reduced_equation (P : Rational n) (r : PrimitiveRep P.vector)
    (p : ℕ) (f : MvPolynomial (Index n) ℤ) (hf : integralEquation f) :
    eval (r.modP p) (MvPolynomial.map (Int.castRingHom (ZMod p)) f) = 0 := by
  rw [PrimitiveRep.modP,eval_map,← eval₂_comp,integral_eval_zero P r f hf,map_zero]

/-- The affine base ratios are unchanged when the *whole* tensor is
made primitive. Cross multiplication survives at bad reduction. -/
theorem reduced_ratio (P : Rational n) (r : PrimitiveRep P.vector)
    (p : ℕ) (i : Fin n) (q : ℚ) (hq : P.base i = some q) (k : Index n) :
    r.modP p (slice k i true) * (q.den : ZMod p) =
      r.modP p (slice k i false) * q.num := by
  have hz : r.z (slice k i true) * (q.den : ℤ) = r.z (slice k i false) * q.num := by
    apply (Int.cast_injective (α := ℚ))
    have hr (j : Index n) : (r.z j : ℚ) = r.scale * P.vector j := congrFun r.represents j
    simp only [Int.cast_mul,Int.cast_natCast,hr,Frame.vector,slice_segre,hq,
      Option.getD_some, Option.isSome_some,↓reduceIte,Bool.false_eq_true,one_mul]
    rw [← Rat.mul_den_eq_num q]
    ring
  simpa [PrimitiveRep.modP] using congrArg (Int.castRingHom (ZMod p)) hz

private theorem transfer {K : Type} [Field K] {a b c d : K}
    (h : a * d = b * c) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hm : c = 0 ∨ d = 0 ∨ c = d) : a = 0 ∨ b = 0 ∨ a = b := by
  rcases hm with rfl | rfl | rfl
  · simp only [mul_zero, mul_eq_zero] at h
    exact Or.inl (h.resolve_right (hcd.resolve_left (not_not.mpr rfl)))
  · rw [mul_zero] at h
    exact Or.inr (Or.inl ((mul_eq_zero.mp h.symm).resolve_right
      (hcd.resolve_right (not_not.mpr rfl))))
  · exact Or.inr (Or.inr (mul_right_cancel₀ (hcd.elim id id) h))

/-- None of the primes need to be discarded in the support calculation
for the integral inverse image of the marked locus. -/
theorem reduction_marked_iff (P : Rational n) (r : PrimitiveRep P.vector)
    (hP : P.point ∉ boundary n) {p : ℕ} [hp : Fact p.Prime] :
    marked (r.modP p) ↔ p ∈ contactPrimes (fun i => (P.base i).getD 0) := by
  rw [rational_boundary_iff] at hP
  push Not at hP
  rw [contactPrimes,mem_biUnion]
  apply exists_congr
  intro i
  obtain ⟨hn,h0,h1⟩ := hP i
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hn
  rw [hq] at h0 h1 ⊢
  simp only [Option.getD_some,ne_eq,Option.some.injEq,mem_univ,true_and] at h0 h1 ⊢
  rw [← meetsMark_iff hp.out h0 h1]
  have hnd : (q.num : ZMod p) ≠ 0 ∨ (q.den : ZMod p) ≠ 0 := by
    have hc := (Rat.isCoprime_num_den q).map (Int.castRingHom (ZMod p))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hc
    by_contra! hh
    simp [hh.1,hh.2] at hc
  simp only [test,mul_eq_zero, sub_eq_zero,or_assoc]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (r.modP_ne_zero hp.out)
    have hk' : r.modP p (slice k i true) ≠ 0 ∨ r.modP p (slice k i false) ≠ 0 := by
      have he : r.modP p (slice k i (k.1 i)) ≠ 0 := by simpa [slice] using hk
      cases ht : k.1 i <;> simp only [ht] at he
      · exact Or.inr he
      · exact Or.inl he
    exact transfer (by rw [mul_comm, ← reduced_ratio P r p i q hq k, mul_comm]) hk' (h k)
  · intro h k
    exact transfer (reduced_ratio P r p i q hq k) hnd h

end Conductor.Diagonal.Graph
