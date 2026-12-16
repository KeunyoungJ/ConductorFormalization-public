module

public import Conductor.DivisionField
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Filtration

/-! Termination of the lower filtration, directly for the integral
closure used in LocalExponent. -/

@[expose] public noncomputable section

namespace Conductor.Local

open Filter

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]

theorem lowerGroup_refl (i : ℕ) : (AlgEquiv.refl : L ≃ₐ[ℚ_[p]] L) ∈ lowerGroup p L i :=
  fun _ => ⟨0,Ideal.zero_mem _,by simp⟩

theorem lowerGroup_antitone : Antitone (lowerGroup p L) := by
  intro i j hij σ hσ x
  obtain ⟨y,hy,h⟩ := hσ x
  exact ⟨y,Ideal.pow_le_pow_right (Nat.add_le_add_right hij 1) hy,h⟩

variable [FiniteDimensional ℚ_[p] L]

/-- The intersection of the lower groups is trivial. Krull intersection
on the integer ring gives equality there, then pass to fractions. -/
theorem lowerGroup_separated (σ : L ≃ₐ[ℚ_[p]] L) (h : ∀ i, σ ∈ lowerGroup p L i) :
    σ = AlgEquiv.refl := by
  let : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq' rfl
  let A := integralClosure ℤ_[p] L
  have : IsNoetherianRing A := integralClosure.isNoetherianRing (A := ℤ_[p]) (K := ℚ_[p]) L
  have : IsFractionRing A L :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[p] ℚ_[p] L A
  let I := Ideal.jacobson (⊥ : Ideal A)
  have hI : I ≠ ⊤ := fun he => bot_ne_top (Ideal.jacobson_eq_top_iff.mp he)
  have hfix (x : A) : σ (algebraMap A L x) = algebraMap A L x := by
    obtain ⟨y,_,hy⟩ := h 0 x
    let y₀ : A := y
    have hm : y₀ ∈ ⨅ i : ℕ, I ^ i := by
      apply Ideal.mem_iInf.mpr
      intro i
      obtain ⟨z,hz,he⟩ := h i x
      have heq : y₀ = (show A from z) := Subtype.ext (hy.trans he.symm)
      rw [heq]
      exact Ideal.pow_le_pow_right (Nat.le_succ i) hz
    rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI,Ideal.mem_bot] at hm
    exact sub_eq_zero.mp (hy.symm.trans (congrArg (algebraMap A L) hm |>.trans (map_zero _)))
  ext x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  rw [map_div₀,hfix,hfix]
  rfl

theorem lowerGroup_eventually :
    ∀ᶠ i in atTop, lowerGroup p L i = {AlgEquiv.refl} := by
  have h : ∀ᶠ i in atTop, ∀ σ : L ≃ₐ[ℚ_[p]] L, σ ∈ lowerGroup p L i → σ = AlgEquiv.refl := by
    apply eventually_all.mpr
    intro σ
    by_cases he : σ = AlgEquiv.refl
    · exact Eventually.of_forall fun _ _ => he
    obtain ⟨i,hi⟩ := not_forall.mp (mt (lowerGroup_separated p L σ) he)
    exact (eventually_ge_atTop i).mono fun j hj hσ =>
      (hi (lowerGroup_antitone p L hj hσ)).elim
  filter_upwards [h] with i hi
  exact Set.Subset.antisymm (fun σ hs => hi σ hs) (Set.singleton_subset_iff.mpr
    (lowerGroup_refl p L i))

end Conductor.Local
