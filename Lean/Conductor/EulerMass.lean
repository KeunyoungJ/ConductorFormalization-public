module

public import Conductor.LocalEuler
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Euler product identity for the masses in v2, (mass).
Finite products include the k=0 term even at primes where that term vanishes. -/

@[expose] public noncomputable section

open Filter Finset
open scoped Classical Topology

namespace Conductor

private def primeValue : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

private def primeSupport (q : ℕ) : Finset Nat.Primes :=
  let f : q.primeFactors ↪ Nat.Primes := ⟨fun p => ⟨p.val,(Nat.mem_primeFactors.mp p.property).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Nat.Primes => z.val) h)⟩
  q.primeFactors.attach.map f

private theorem mem_primeSupport {q : ℕ} {p : Nat.Primes} :
    p ∈ primeSupport q ↔ p.val ∈ q.primeFactors := by
  simp only [primeSupport, Finset.mem_map]
  exact ⟨fun ⟨t,_,ht⟩ => (congrArg (fun z : Nat.Primes => z.val) ht) ▸ t.property,
    fun hp => ⟨⟨p.val,hp⟩, Finset.mem_attach .., Subtype.ext rfl⟩⟩

private theorem mem_factored_primes (P : Finset Nat.Primes) (q : ℕ) :
    q ∈ Nat.factoredNumbers (P.map primeValue) ↔ q ≠ 0 ∧ primeSupport q ⊆ P := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  constructor
  · rintro ⟨h0,hP⟩
    refine ⟨h0, fun p hp => ?_⟩
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (hP (mem_primeSupport.mp hp))
    exact Subtype.ext he ▸ ht
  · rintro ⟨h0,hP⟩
    refine ⟨h0, fun p hp => ?_⟩
    let t : Nat.Primes := ⟨p,(Nat.mem_primeFactors.mp hp).1⟩
    exact Finset.mem_map.mpr ⟨t, hP (mem_primeSupport.mpr hp), rfl⟩

private def partialMass (h : ArithmeticInputs) (P : Finset Nat.Primes) (q : ℕ) : ℝ :=
  if q ∈ Nat.factoredNumbers (P.map primeValue) then
    ∏ p ∈ P, weightedDensity h p (q.factorization p.val)
  else 0

private theorem factorization_factored_step {P : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∉ P)
    (j : ℕ) (q : Nat.factoredNumbers (P.map primeValue)) (r : Nat.Primes) :
    (p.val ^ j * q.val).factorization r.val =
      if r = p then j else q.val.factorization r.val := by
  have hp' : p.val ∉ P.map primeValue := by
    intro hm
    obtain ⟨r,hr,h⟩ := Finset.mem_map.mp hm
    exact hp (Subtype.ext h ▸ hr)
  have hn := Nat.ne_zero_of_mem_factoredNumbers q.property
  have hcop := p.property.factoredNumbers_coprime hp' q.property
  rw [Nat.factorization_mul (pow_ne_zero _ p.property.ne_zero) hn, Finsupp.add_apply,
    p.property.factorization_pow, Finsupp.single_apply]
  by_cases hr : r = p
  · subst r
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.factorization_eq_zero_of_not_dvd
      ((p.property.coprime_iff_not_dvd).mp hcop), add_zero]
  · have he : p.val ≠ r.val := fun h => hr (Subtype.ext h.symm)
    rw [ite_eq_right hr, ite_eq_right he, zero_add]

private theorem hasSum_partialFactored (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (P : Finset Nat.Primes) :
    HasSum (fun q : Nat.factoredNumbers (P.map primeValue) =>
      ∏ p ∈ P, weightedDensity h p (q.val.factorization p.val))
      (∏ p ∈ P, ∑' k, weightedDensity h p k) := by
  induction P using Finset.induction with
  | empty =>
    change HasSum (fun _ : Nat.factoredNumbers ∅ => (1 : ℝ)) 1
    rw [Nat.factoredNumbers_empty]
    exact hasSum_singleton 1 (fun _ => 1)
  | insert p P hp ih =>
    simp only [Finset.prod_insert hp]
    have hp' : p.val ∉ P.map primeValue := by
      intro hm
      obtain ⟨r,hr,h⟩ := Finset.mem_map.mp hm
      exact hp (Subtype.ext h ▸ hr)
    let e := Nat.equivProdNatFactoredNumbers p.property hp'
    change HasSum (fun q : Nat.factoredNumbers ((insert p P).map primeValue) =>
      weightedDensity h p (q.val.factorization p.val) *
        ∏ r ∈ P, weightedDensity h r (q.val.factorization r.val)) _
    rw [Finset.map_insert]
    change HasSum (fun q : Nat.factoredNumbers (insert p.val (P.map primeValue)) =>
      weightedDensity h p (q.val.factorization p.val) *
        ∏ r ∈ P, weightedDensity h r (q.val.factorization r.val)) _
    apply e.hasSum_iff.mp
    have he (v : ℕ × Nat.factoredNumbers (P.map primeValue)) :
        (weightedDensity h p ((e v).val.factorization p.val) *
          ∏ r ∈ P, weightedDensity h r ((e v).val.factorization r.val)) =
          weightedDensity h p v.1 * ∏ r ∈ P, weightedDensity h r (v.2.val.factorization r.val) := by
      simp only [e, Nat.equivProdNatFactoredNumbers_apply', factorization_factored_step hp, ite_true]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by
        have hn : r ≠ p := fun he => hp (he ▸ hr)
        rw [ite_eq_right hn]
    have h₁ := summable_weightedDensity h hs p
    have h₂ := ih.summable
    have hnon (q : Nat.factoredNumbers (P.map primeValue)) :
        0 ≤ ∏ p ∈ P, weightedDensity h p (q.val.factorization p.val) :=
      Finset.prod_nonneg (fun _ _ => weightedDensity_nonneg ..)
    exact (h₁.hasSum.mul ih (h₁.mul_of_nonneg h₂ (weightedDensity_nonneg h p) hnon)).congr_fun he

private theorem tsum_partialMass (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (P : Finset Nat.Primes) :
    ∑' q, partialMass h P q = ∏ p ∈ P, ∑' k, weightedDensity h p k := by
  rw [← (hasSum_partialFactored h hs P).tsum_eq]
  refine (tsum_congr fun q => ?_).trans
    (_root_.tsum_subtype (Nat.factoredNumbers (P.map primeValue))
      (fun q => ∏ p ∈ P, weightedDensity h p (q.factorization p.val))).symm
  by_cases hq : q ∈ Nat.factoredNumbers (P.map primeValue)
  · rw [partialMass, ite_eq_left hq, Set.indicator_of_mem hq]
  · rw [partialMass, ite_eq_right hq, Set.indicator_of_notMem hq]

private theorem primeSupport_prod_pow (q : ℕ) (hq : q ≠ 0) :
    ∏ p ∈ primeSupport q, p.val^q.factorization p.val = q := by
  unfold primeSupport
  rw [Finset.prod_map]
  change (∏ p ∈ q.primeFactors.attach, (fun i : ℕ => i^q.factorization i) p.val) = _
  rw [Finset.prod_attach q.primeFactors (fun i => i^q.factorization i)]
  exact (Nat.prod_primeFactors_pow_factorization hq).symm

private theorem prod_baseWeights {P : Finset Nat.Primes} {q : ℕ}
    (hP : primeSupport q ⊆ P) (hq : q ≠ 0) :
    (∏ p ∈ P, (p.val : ℝ) ^ (5 * (q.factorization p.val : ℝ) / 6)) = mainScale q := by
  rw [← Finset.prod_subset hP (by
    intro p _ hp
    rw [show q.factorization p.val = 0 from Finsupp.notMem_support_iff.mp
      (fun he => hp (mem_primeSupport.mpr he))]
    simp)]
  have he (S : Finset Nat.Primes) :
      ∏ p ∈ S, (p.val : ℝ) ^ (5 * (q.factorization p.val : ℝ) / 6) =
        (↑(∏ p ∈ S, p.val^q.factorization p.val) : ℝ) ^ (5/6 : ℝ) := by
    induction S using Finset.induction with
    | empty => simp
    | insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      congr 2
      ring
  rw [he, primeSupport_prod_pow q hq]
  rfl

private theorem partialMass_bound (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r)
    (P : Finset Nat.Primes) (q : ℕ) :
    ‖partialMass h P q‖ ≤ weightedCover h (5/6) q := by
  unfold partialMass
  split
  · rename_i he
    obtain ⟨hq,hP⟩ := (mem_factored_primes P q).mp he
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => weightedDensity_nonneg ..))]
    unfold weightedDensity
    rw [Finset.prod_mul_distrib, prod_baseWeights hP hq]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine (Finset.prod_le_prod₀ (fun p _ => localDensity_nonneg h p _) (fun p _ =>
      localDensity_le_primeCoverMass h p hs _)).trans_eq ?_
    rw [← Finset.prod_subset hP (by
      intro p _ hp
      rw [show q.factorization p.val = 0 from Finsupp.notMem_support_iff.mp
        (fun he => hp (mem_primeSupport.mpr he)), primeCoverMass_zero])]
    unfold primeSupport coverMass
    rw [Finset.prod_map, ← Finset.prod_attach q.primeFactors (fun p => coverFactor h p (q.factorization p))]
    exact Finset.prod_congr rfl fun p _ => by
      rw [coverFactor, dite_eq_left (Nat.mem_primeFactors.mp p.property).1]
      rfl
  · rw [norm_zero]
    exact weightedCover_nonneg ..

/-- The sum of the fixed-q masses is the complete Euler product. -/
theorem hasSum_fixedDensity (h : ArithmeticInputs)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) :
    HasSum (fun q : ℕ => mainScale q * fixedDensity (localDensity h) q)
      (densityProduct (localDensity h)) := by
  let g (q : ℕ) := mainScale q * fixedDensity (localDensity h) q
  have hsum : Summable (weightedCover h (5/6)) := summable_weighted_coverMass h (by norm_num) (by norm_num)
  have hPoint (q : ℕ) : Tendsto (partialMass h · q) atTop (𝓝 (g q)) := by
    by_cases hq : q = 0
    · subst q
      have he (P : Finset Nat.Primes) : partialMass h P 0 = 0 := by
        simp [partialMass, mem_factored_primes]
      simp_rw [he, g, mainScale, Nat.cast_zero, Real.zero_rpow (by norm_num : (5/6 : ℝ) ≠ 0), zero_mul]
      exact tendsto_const_nhds
    have hprod := (multipliable_localDensity_factorization h hs q).hasProd
    have ht : Tendsto (fun P : Finset Nat.Primes =>
        mainScale q * ∏ p ∈ P, localDensity h p (q.factorization p.val)) atTop (𝓝 (g q)) :=
      tendsto_const_nhds.mul hprod
    refine ht.congr' ((eventually_ge_atTop (primeSupport q)).mono fun P hP => ?_)
    change mainScale q * (∏ p ∈ P, localDensity h p (q.factorization p.val)) = partialMass h P q
    unfold partialMass
    rw [ite_eq_left ((mem_factored_primes P q).mpr ⟨hq,hP⟩)]
    simp only [weightedDensity, Finset.prod_mul_distrib, prod_baseWeights hP hq]
  have hBound : ∀ᶠ P : Finset Nat.Primes in atTop, ∀ q, ‖partialMass h P q‖ ≤ weightedCover h (5/6) q :=
    Eventually.of_forall (fun P q => partialMass_bound h hs P q)
  have ht := tendsto_tsum_of_dominated_convergence hsum hPoint hBound
  have hprod := (densityProduct_hasProd_pos h hs).1
  have hprod' : Tendsto (fun P : Finset Nat.Primes => ∑' q, partialMass h P q) atTop
      (𝓝 (densityProduct (localDensity h))) := by
    simp_rw [tsum_partialMass h hs]
    exact hprod
  have hh (q : ℕ) : ‖g q‖ ≤ weightedCover h (5/6) q :=
    le_of_tendsto (hPoint q).norm (Eventually.of_forall fun P => partialMass_bound h hs P q)
  have hg := (hsum.of_norm_bounded hh).hasSum
  rwa [tendsto_nhds_unique ht hprod'] at hg

end Conductor
