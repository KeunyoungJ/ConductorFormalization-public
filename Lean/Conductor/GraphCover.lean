module

public import Conductor.GraphInversion

/-! Pointwise classification for the finite, reciprocal and mixed charts. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem baseAt_rebase (q : Model n) {k l : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hl : X l ∉ q.val.asHomogeneousIdeal) (hbase : l.1 = k.1) (i : Fin n) (c : Bool) :
    factorAt q l (.inl i) c = factorAt q k (.inl i) c := by
  have hs := coordinatesAt_substitute_mul q hk l (.inl i) c
  rw [show pack l (.inl i) = pack k (.inl i) from congrFun hbase i, factorAt_pivot q hk,
    mul_one, ← coordinatesAt_rebase q.val hl] at hs
  apply mul_right_cancel₀ ((coordinatesAt_ne_zero q.val hk l).mpr hl)
  exact hs.trans (mul_comm _ _)

theorem slicesAt_raw_rebase (q : Model n) {k l : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hl : X l ∉ q.val.asHomogeneousIdeal) (hbase : l.1 = k.1) :
    rawAt (slicesAt q l) = rawAt (slicesAt q k) := by
  have ha : slicesAt q l ∘ numeratorSlice = slicesAt q k ∘ numeratorSlice :=
    funext fun i => baseAt_rebase q hk hl hbase i true
  have hb : slicesAt q l ∘ denominatorSlice = slicesAt q k ∘ denominatorSlice :=
    funext fun i => baseAt_rebase q hk hl hbase i false
  rw [rawAt, rawAt,ha,hb]

/-- Every point is in a polynomial pivot chart, or admits a pivot whose
four original direction sections are all nonzero in the normalized base. -/
theorem exists_chart_pivot [NeZero n] (q : Model n) :
    (∃ p : Pivot n, q ∈ p.openChart) ∨ (∃ p : Pivot n, q ∈ p.reciprocalChart.openChart) ∨
      ∃ (k : Index n) (_ : X k ∉ q.val.asHomogeneousIdeal),
        ∀ d : DirectionFactor, selectDirection (rawAt (slicesAt q k)) d (pack k (.inr d)) ≠ 0 := by
  obtain ⟨k,hk⟩ := exists_pivot q.val
  let a (i : Fin n) := slicesAt q k (numeratorSlice i)
  let b (i : Fin n) := slicesAt q k (denominatorSlice i)
  by_cases hdiag : ∀ i j, a i * b j = a j * b i
  · by_cases hfinite : ∀ i, b i ≠ 0
    · exact Or.inl (exists_common_pivot_of_diagonal q hk hfinite hdiag)
    · obtain ⟨i,hi⟩ := not_forall.mp hfinite
      have hbi : b i = 0 := not_ne_iff.mp hi
      have hai : a i ≠ 0 := by
        have h := factorAt_pivot q hk (.inl i)
        change factorAt q k (.inl i) (k.1 i) = 1 at h
        cases he : k.1 i
        · have hb₁ : b i = 1 := by
            change factorAt q k (.inl i) false = 1
            simpa only [he] using h
          exact False.elim (zero_ne_one (hbi.symm.trans hb₁))
        · have ha₁ : a i = 1 := by
            change factorAt q k (.inl i) true = 1
            simpa only [he] using h
          exact ha₁.trans_ne one_ne_zero
      have hinfty (j : Fin n) : b j = 0 := by
        have he := hdiag i j
        rw [hbi,mul_zero] at he
        exact (mul_eq_zero.mp he).resolve_left hai
      exact Or.inr (Or.inl (Pivot.exists_reciprocal_chart_of_infinity_diagonal q hk hinfty))
  · push Not at hdiag
    obtain ⟨l,hlbase,hl,hd⟩ := exists_raw_pivot q hk hdiag
    exact Or.inr (Or.inr ⟨l,hl,by simpa only [slicesAt_raw_rebase q hk hl hlbase] using hd⟩)

end Conductor.Diagonal.Graph
