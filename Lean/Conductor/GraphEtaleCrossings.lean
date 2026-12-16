module

public import Conductor.GraphSNC
public import Conductor.JacobianEtale

/-! Étale coordinates for the reduced boundary. The graph is covered
by Zariski-open neighborhoods whose boundary is the pullback of a
union of coordinate hyperplanes under an étale map to affine space. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open AlgebraicGeometry CategoryTheory Finset MvPolynomial

variable {n : ℕ}

/-- Zariski neighborhoods with étale coordinates in which the given
closed support is the union of the selected coordinate hyperplanes. -/
def HasEtaleCrossingCharts {W : Scheme.{0}} (f : W ⟶ Spec (CommRingCat.of ℚ))
    (D : Set W) (n : ℕ) : Prop :=
  ∀ x : W, ∃ (V : Scheme.{0}) (j : V ⟶ W) (e : V ⟶ Spec (CommRingCat.of (PolynomialRing n)))
    (I : Finset (Fin n)) (v : V),
    IsOpenImmersion j ∧ Etale e ∧ j v = x ∧
      e ≫ Spec.map (CommRingCat.ofHom (C (σ := Fin n) (R := ℚ))) = j ≫ f ∧
      (∀ i ∈ I, X i ∈ (e v).asIdeal) ∧
      j ⁻¹' D = e ⁻¹' PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}

theorem HasCrossingCharts.hasEtaleCrossingCharts {W : Scheme.{0}} {D : Set W}
    (f : W ⟶ Spec (CommRingCat.of ℚ)) (hD : IsClosed D) (h : HasCrossingCharts D n) :
    HasEtaleCrossingCharts f D n := by
  intro x
  obtain ⟨s,B,j,hj,⟨p,rfl⟩,_,hI,hB⟩ := h x
  let A := PolynomialRing n
  let R := Localization.Away s
  let b := algebraMap A R
  let q : PrimeSpectrum A := PrimeSpectrum.comap b p
  have hs : s ∉ q.asIdeal := fun hm => p.isPrime.ne_top
    (p.asIdeal.eq_top_of_isUnit_mem hm (IsLocalization.Away.algebraMap_isUnit s))
  obtain ⟨y,I,u,he,hu,hd,hy⟩ := hB q hs
  let r := u * jacobianDet y
  let t := b r
  let T := Localization.Away t
  let l := algebraMap R T
  let e₀ : A →+* T := (algebraMap A T).comp (bind₁ y).toRingHom
  let g : Spec (CommRingCat.of T) ⟶ principalPatch s := Spec.map (CommRingCat.ofHom l)
  have hg : IsOpenImmersion g := by
    let e' := basicOpenIsoSpecAway (R := CommRingCat.of R) t
    have hgl : g = e'.inv ≫ (show (Spec (CommRingCat.of R)).Opens from PrimeSpectrum.basicOpen t).ι := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) t]
      exact (e'.inv_hom_id_assoc _).symm.trans (Category.id_comp _).symm
    rw [hgl]
    infer_instance
  have hpt : p ∈ PrimeSpectrum.basicOpen t :=
    fun hmem => (p.isPrime.mem_or_mem (by simpa only [r,t,map_mul] using hmem)).elim hu hd
  have hp : p ∈ Set.range g := by
    change p ∈ Set.range (PrimeSpectrum.comap l)
    rw [PrimeSpectrum.localization_away_comap_range T t]
    exact hpt
  obtain ⟨v,hv⟩ := hp
  have hunit : IsUnit (algebraMap A T u) ∧ IsUnit (algebraMap A T (jacobianDet y)) := by
    have h' := IsLocalization.Away.algebraMap_isUnit (S := T) t
    change IsUnit (l (b (u * jacobianDet y))) at h'
    rw [← IsScalarTower.algebraMap_apply A R T, map_mul,IsUnit.mul_iff] at h'
    exact h'
  let e : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom e₀)
  have het : Etale e := by
    let : IsLocalization.Away (s * r) T := IsLocalization.Away.mul' R T s r
    apply HasRingHomProperty.Spec_iff.mpr
    exact coordinateMap_etale y (s * r) hunit.2
  let : IsOpenImmersion j := hj
  let : IsOpenImmersion g := hg
  refine ⟨_,g ≫ j,e,I,v,inferInstance,het,?_,?_,?_,?_⟩
  · rw [Scheme.Hom.comp_apply,hv]
  · apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  · intro i hi
    have heq : e₀ (X i) = l (b (y i)) := by
      dsimp only [e₀]
      rw [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bind₁_X_right,
        IsScalarTower.algebraMap_apply A R T]
    change e₀ (X i) ∈ (show PrimeSpectrum T from v).asIdeal
    rw [heq]
    have hh : b (y i) ∈ (g v).asIdeal ↔ l (b (y i)) ∈ (show PrimeSpectrum T from v).asIdeal := Iff.rfl
    rw [← hh,hv]
    exact hy i hi
  · have hZ : j ⁻¹' D = PrimeSpectrum.zeroLocus {b B} := by
      rw [← PrimeSpectrum.zeroLocus_span,← hI,PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact (hD.preimage j.continuous).closure_eq.symm
    ext v'
    change j (g v') ∈ D ↔ e v' ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}
    have hh : j (g v') ∈ D ↔ b B ∈ (g v').asIdeal := by
      change g v' ∈ j ⁻¹' D ↔ _
      rw [hZ]
      exact (PrimeSpectrum.mem_zeroLocus (show PrimeSpectrum R from g v') _).trans
        Set.singleton_subset_iff
    refine hh.trans (?_ : _ ↔ _)
    refine Iff.trans ?_ ((PrimeSpectrum.mem_zeroLocus (show PrimeSpectrum A from e v') _).trans
      Set.singleton_subset_iff).symm
    change l (b B) ∈ (show PrimeSpectrum T from v').asIdeal ↔
      e₀ (∏ i ∈ I, X i) ∈ (show PrimeSpectrum T from v').asIdeal
    rw [← IsScalarTower.algebraMap_apply A R T,he,map_mul]
    rw [mul_comm,Ideal.mul_unit_mem_iff_mem _ hunit.1]
    have heq : ∏ i ∈ I, (algebraMap A T) (y i) = ∏ i ∈ I, e₀ (X i) := by
      apply prod_congr rfl
      intro i _
      change algebraMap A T (y i) = algebraMap A T ((bind₁ y) (X i))
      rw [bind₁_X_right]
    rw [map_prod,map_prod,heq]

namespace Graph

theorem boundary_hasEtaleCrossingCharts (n : ℕ) [NeZero n] :
    HasEtaleCrossingCharts (toSpec n) (Set.range (boundaryIdeal n).subschemeι) n :=
  (boundary_hasCrossingCharts n).hasEtaleCrossingCharts (toSpec n) (by
    rw [boundary_range]
    exact boundary_closed n)

end Graph

end Conductor.Diagonal
