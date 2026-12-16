module

public import Conductor.DiagonalHeight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational-point conclusion of (1.1) and the separate comparison needed
on the diagonal blowup. Neither proposition is assumed as a Lean axiom.
See v2 §2, eq:vojta and eq:diagonal. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial

def primeSum (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log (p : ℝ)

/-- W carries the Zariski topology. A proper closed subset of W can
contain every rational point, hence properness is tested on W itself. -/
structure HeightData (W : Type*) where
  Point : Type
  point : Point → W
  boundary : Set W
  canonical : Point → ℝ
  divisor : Point → ℝ
  big : Point → ℝ
  contact : Point → Finset ℕ
  prime : ∀ P p, p ∈ contact P → p.Prime

variable {W : Type*} [TopologicalSpace W] {n : ℕ} [NeZero n]

/-- Only the *conclusion* of OpenAI Theorem A (1.1), p. 2, for degree
one over Q and S = {∞}. It is applicable only after verifying the
geometric hypotheses and the meanings of the height and contact data. -/
def TruncatedInequality (H : HeightData W) (τ : ℝ) : Prop :=
  ∃ (Z : Set W) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ H.boundary ⊆ Z ∧
    ∀ P, H.point P ∉ Z →
      H.canonical P + H.divisor P ≤ primeSum (H.contact P) + τ * H.big P + C

def OpenTuple (x : Fin n → ℚ) : Prop :=
  (∀ i, x i ≠ 0 ∧ x i ≠ 1) ∧ ∃ i j, x i ≠ x j

def productHeight (x : Fin n → ℚ) : ℝ := ∑ i, Real.log (ratHeight (x i))

def contactPrimes (x : Fin n → ℚ) : Finset ℕ :=
  Finset.univ.biUnion fun i => ratioPrimes (x i)

def MeetsMark (p : ℕ) (u : ℚ) : Prop :=
  (u.num : ZMod p) = 0 ∨ (u.den : ZMod p) = 0 ∨ (u.num : ZMod p) = u.den

theorem meetsMark_iff {p : ℕ} (hp : p.Prime) {u : ℚ} (h0 : u ≠ 0) (h1 : u ≠ 1) :
    MeetsMark p u ↔ p ∈ ratioPrimes u := by
  have ha := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h0)
  have hc : (u.num - (u.den : ℤ)).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply h1
    rw [← Rat.num_div_den u, sub_eq_zero.mp h, Int.cast_natCast,
      div_self (Nat.cast_ne_zero.mpr u.den_nz)]
  have dvd (a : ℤ) : (a : ZMod p) = 0 ↔ p ∣ a.natAbs := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have diff : (u.num : ZMod p) = u.den ↔ p ∣ (u.num - (u.den : ℤ)).natAbs := by
    rw [← dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
  simp only [MeetsMark, ratioPrimes, Finset.mem_union, Nat.mem_primeFactors, hp,
    and_iff_left ha, and_iff_left hc, and_iff_left u.den_nz, dvd, diff,
    ZMod.natCast_eq_zero_iff, true_and, or_assoc]

/-- Obligations for the lift on the complement of the marked boundary
and the diagonal. The two height comparisons keep the first exceptional
terms separate. No parameter of the spacing problem occurs here. -/
structure ChartComparison (H : HeightData W) (n : ℕ) [NeZero n] where
  lift : {x : Fin n → ℚ // OpenTuple x} → H.Point
  dense : DenseRange (H.point ∘ lift)
  principal : ∀ (U : Set W), IsOpen U → ∀ x, H.point (lift x) ∈ U →
    ∃ f : MvPolynomial (Fin n) ℚ, eval x.val f ≠ 0 ∧
      ∀ y, eval y.val f ≠ 0 → H.point (lift y) ∈ U
  bad : Finset ℕ
  contact : ∀ x p, p ∈ H.contact (lift x) → p ∉ bad → ∃ i, MeetsMark p (x.val i)
  error : ℝ
  big : ∀ x, |H.big (lift x) - productHeight x.val| ≤ error
  canonical : ∀ x, |H.canonical (lift x) -
    (-2 * productHeight x.val + ((n : ℝ) - 1) * markedHeight x.val +
      ((n : ℝ) - 2) * exceptionalHeight x.val)| ≤ error
  divisor : ∀ x, |H.divisor (lift x) -
    (3 * productHeight x.val - ((n : ℝ) - 1) * markedHeight x.val)| ≤ error

theorem ChartComparison.contact_subset {H : HeightData W} (G : ChartComparison H n)
    (x : {x : Fin n → ℚ // OpenTuple x}) :
    H.contact (G.lift x) ⊆ G.bad ∪ contactPrimes x.val := by
  intro p hp
  apply Finset.mem_union.mpr
  by_cases hbad : p ∈ G.bad
  · exact Or.inl hbad
  obtain ⟨i,hi⟩ := G.contact x p hp hbad
  exact Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    (meetsMark_iff (H.prime _ p hp) (x.property.1 i).1 (x.property.1 i).2).mp hi⟩)

theorem primeSum_union_le (s t : Finset ℕ) :
    primeSum (s ∪ t) ≤ primeSum s + primeSum t := by
  unfold primeSum
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem primeSum_ratioPrimes (u : ℚ) :
    primeSum (ratioPrimes u) = Real.log (ratRadical u) := by
  have h (p : ℕ) (hp : p ∈ ratioPrimes u) : (p : ℝ) ≠ 0 := by
    rw [← primeFactors_ratRadical] at hp
    exact Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
  rw [ratRadical, Nat.cast_prod, Real.log_prod h]
  rfl

omit [NeZero n] in
theorem primeSum_contactPrimes_le (x : Fin n → ℚ) :
    primeSum (contactPrimes x) ≤ ∑ i, Real.log (ratRadical (x i)) := by
  suffices ∀ s : Finset (Fin n), primeSum (s.biUnion fun i => ratioPrimes (x i)) ≤
      ∑ i ∈ s, Real.log (ratRadical (x i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [primeSum]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi, ← primeSum_ratioPrimes]
    exact (primeSum_union_le _ _).trans (add_le_add le_rfl ih)

/-- A single affine polynomial excludes both the fixed exceptional
set and the small diagonal. We need no bound on its degree. -/
theorem ChartComparison.avoid {H : HeightData W} (G : ChartComparison H n) (hn : 3 ≤ n)
    {Z : Set W} (hZ : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ f : MvPolynomial (Fin n) ℚ, f ≠ 0 ∧ ∀ x : Fin n → ℚ,
      (∀ i, x i ≠ 0 ∧ x i ≠ 1) → eval x f ≠ 0 →
      ∃ hx : OpenTuple x, H.point (G.lift ⟨x,hx⟩) ∉ Z := by
  obtain ⟨x,hx⟩ := G.dense.exists_mem_open hZ.isOpen_compl (Set.nonempty_compl.mpr hp)
  obtain ⟨g,hg,hU⟩ := G.principal _ hZ.isOpen_compl x hx
  let i : Fin n := ⟨1, by omega⟩
  have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
  have hne : (X i - X 0 : MvPolynomial (Fin n) ℚ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hi (X_injective h))
  refine ⟨g * (X i - X 0), mul_ne_zero (fun he => hg (by rw [he, map_zero])) hne, ?_⟩
  intro y hy he
  rw [map_mul, map_sub, eval_X, eval_X] at he
  have hout : OpenTuple y := ⟨hy,i,0,sub_ne_zero.mp (right_ne_zero_of_mul he)⟩
  exact ⟨hout,hU ⟨y,hout⟩ (left_ne_zero_of_mul he)⟩

/-- An intermediate result of the project, not an external input. -/
def DiagonalBound (n : ℕ) [NeZero n] (τ : ℝ) : Prop :=
  ∃ (f : MvPolynomial (Fin n) ℚ) (C : ℝ), f ≠ 0 ∧
    ∀ x : Fin n → ℚ, (∀ i, x i ≠ 0 ∧ x i ≠ 1) → eval x f ≠ 0 →
      (∃ i j, x i ≠ x j) ∧
      ((n : ℝ) - 2) * exceptionalHeight x ≤
        (∑ i, (Real.log (ratRadical (x i)) - (1-τ) * Real.log (ratHeight (x i)))) + C

theorem diagonalBound_of_truncated {H : HeightData W} (G : ChartComparison H n)
    (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hA : TruncatedInequality H τ) :
    DiagonalBound n τ := by
  obtain ⟨Z,C,hZ,hp,_,hA⟩ := hA
  obtain ⟨f,hf,hout⟩ := G.avoid hn hZ hp
  refine ⟨f, C + primeSum G.bad + (2+τ)*G.error, hf, ?_⟩
  intro x hx he
  obtain ⟨hx',hz⟩ := hout x hx he
  let y : {x : Fin n → ℚ // OpenTuple x} := ⟨x,hx'⟩
  refine ⟨hx'.2, ?_⟩
  have hc : primeSum (H.contact (G.lift y)) ≤ primeSum G.bad +
      ∑ i, Real.log (ratRadical (x i)) := by
    refine le_trans ?_ ((primeSum_union_le G.bad (contactPrimes x)).trans
      (add_le_add le_rfl (primeSum_contactPrimes_le x)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (G.contact_subset y)
      (fun p _ _ => Real.log_natCast_nonneg p)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hL := mul_le_mul_of_nonneg_left (abs_le.mp (G.big y)).2 hτ.le
  have hK := (abs_le.mp (G.canonical y)).1
  have hD := (abs_le.mp (G.divisor y)).1
  dsimp only [y, productHeight] at hc hL hK hD
  linarith only [hc, hL, hK, hD, hA (G.lift y) hz]

end Conductor.Diagonal
