module

public import Conductor.GlobalConductor
public import Mathlib.NumberTheory.Padics.ProperSpace
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
v2, §4.1. A pointwise statement for a single nonsingular equation gives a
uniform modulus on each fixed k stratum. At singular points one must instead
use the conductor bound. No residue proportions or moduli are inputs.
-/

@[expose] public noncomputable section

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open scoped Classical Function

namespace Conductor.Local

variable (p : ℕ) [Fact p.Prime]

abbrev Pair (p : ℕ) [Fact p.Prime] := ℤ_[p] × ℤ_[p]

def curve (x : Pair p) : WeierstrassCurve ℚ_[p] := ⟨0, 0, 0, x.1, x.2⟩

instance (x : Pair p) : (curve p x).IsShortNF := ⟨rfl, rfl, rfl⟩

def disc (x : Pair p) : ℤ_[p] := -16 * (4 * x.1 ^ 3 + 27 * x.2 ^ 2)

theorem curve_delta (x : Pair p) : (curve p x).Δ = (disc p x : ℚ_[p]) := by
  rw [Δ_of_isShortNF]
  simp [curve, disc]
  rfl

def primitiveAt (x : Pair p) : Prop :=
  ¬ ((p : ℤ_[p]) ^ 4 ∣ x.1 ∧ (p : ℤ_[p]) ^ 6 ∣ x.2)

def residue (n : ℕ) (x : Pair p) : ZMod (p ^ n) × ZMod (p ^ n) :=
  (PadicInt.toZModPow n x.1, PadicInt.toZModPow n x.2)

/-- Česnavičius–Imai, Proposition 3.2(iv), restricted to integral short equations,
K = K' = ℚₚ, identity on the truncated rings. The precision depends on x. -/
def StabilityInput : Prop :=
  ∀ x : Pair p, disc p x ≠ 0 → ∃ n : ℕ, ∀ y : Pair p, disc p y ≠ 0 →
    residue p n x = residue p n y → ∀ f : ℕ,
      HasExponent p (curve p x) f → HasExponent p (curve p y) f

/-- The set whose Haar probability in ℤₚ² is μₚ(k). The addition formulation
avoids silently truncating a negative difference of natural numbers. -/
def stratum (h : ArithmeticInput p) (k : ℕ) : Set (Pair p) :=
  {x | primitiveAt p x ∧ disc p x ≠ 0 ∧
    (disc p x).valuation = k + exponent p h (curve p x)}

theorem valuation_le_of_mem_stratum (h : ArithmeticInput p) {k : ℕ} {x : Pair p}
    (hx : x ∈ stratum p h k) : (disc p x).valuation ≤ k + conductorBound p := by
  have hn : (curve p x).Δ ≠ 0 := by rw [curve_delta, Ne, PadicInt.coe_eq_zero]; exact hx.2.1
  rw [hx.2.2]
  exact Nat.add_le_add_left (exponent_spec p h _ hn).2 _

theorem exponent_le_disc (h : ArithmeticInput p) {x : Pair p} (hx : disc p x ≠ 0) :
    exponent p h (curve p x) ≤ (disc p x).valuation := by
  have hn : (curve p x).Δ ≠ 0 := by rwa [curve_delta, Ne, PadicInt.coe_eq_zero]
  obtain ⟨C, hC⟩ := (curve p x).exists_isMinimal ℤ_[p]
  have hi : (curve p x).IsIntegral ℤ_[p] := ⟨⟨⟨0, 0, 0, x.1, x.2⟩, by
    ext <;> simp [curve, baseChange]⟩⟩
  have hlift : (C⁻¹ • (C • curve p x)).IsIntegral ℤ_[p] := by rwa [inv_smul_smul]
  have he := hC.val_Δ_maximal.le hlift
  simp only [inv_smul_smul, one_smul] at he
  change (valuation_Δ_aux ℤ_[p] (curve p x)).val ≤
    (valuation_Δ_aux ℤ_[p] (C • curve p x)).val at he
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at he
  have hm : (C • curve p x).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hn
  have hval := (ShortModel.valuation_le_iff_padic_valuation_ge p hn hm).mp he
  rw [curve_delta, PadicInt.valuation_coe] at hval
  exact_mod_cast (h.oggSaito _ _ (exponent_spec p h _ hn).1 C hC).trans hval

theorem iUnion_stratum (h : ArithmeticInput p) :
    (⋃ k : ℕ, stratum p h k) = {x | primitiveAt p x} \ {x | disc p x = 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨hk.1, hk.2.1⟩
  · intro hx
    have hn : disc p x ≠ 0 := hx.2
    exact Set.mem_iUnion.mpr ⟨_, hx.1, hn,
      (Nat.sub_add_cancel (exponent_le_disc p h hn)).symm⟩

theorem pairwise_disjoint_stratum (h : ArithmeticInput p) :
    Pairwise (Disjoint on stratum p h) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hx hy => hij ?_
  exact Nat.add_right_cancel (hx.2.2.symm.trans hy.2.2)

theorem reduce_eq_zero (a : ℤ_[p]) (m : ℕ) :
    PadicInt.toZModPow m a = 0 ↔ (p : ℤ_[p]) ^ m ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem reduce_mono {a b : ℤ_[p]} {m n : ℕ} (hm : m ≤ n)
    (he : PadicInt.toZModPow n a = PadicInt.toZModPow n b) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [← PadicInt.cast_toZModPow m n hm, ← PadicInt.cast_toZModPow m n hm b, he]

theorem residue_mono {x y : Pair p} {m n : ℕ} (hm : m ≤ n)
    (he : residue p n x = residue p n y) : residue p m x = residue p m y :=
  Prod.ext (reduce_mono p hm (congrArg Prod.fst he)) (reduce_mono p hm (congrArg Prod.snd he))

theorem primitiveAt_iff {x y : Pair p} {n : ℕ} (hn : 6 ≤ n)
    (he : residue p n x = residue p n y) : primitiveAt p x ↔ primitiveAt p y := by
  have h₁ := reduce_mono p (show 4 ≤ n by omega) (a := x.1) (b := y.1) (congrArg Prod.fst he)
  have h₂ := reduce_mono p hn (a := x.2) (b := y.2) (congrArg Prod.snd he)
  simp only [primitiveAt, ← reduce_eq_zero, h₁, h₂]

theorem disc_reduce {x y : Pair p} {n : ℕ} (he : residue p n x = residue p n y) :
    PadicInt.toZModPow n (disc p x) = PadicInt.toZModPow n (disc p y) := by
  obtain ⟨a, b⟩ := Prod.mk.inj he
  simp only [disc, map_mul, map_add, map_pow, a, b]

theorem order_preserved {a b : ℤ_[p]} {n : ℕ} (ha : a ≠ 0) (hn : a.valuation < n)
    (he : PadicInt.toZModPow n a = PadicInt.toZModPow n b) :
    b ≠ 0 ∧ a.valuation = b.valuation := by
  have hv (x : ℤ_[p]) (hx : x ≠ 0) (t : ℕ) :
      PadicInt.toZModPow t x = 0 ↔ t ≤ x.valuation := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.mem_span_pow_iff_le_valuation x hx]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero, hv _ ha] at he
    omega
  have h₁ := reduce_mono p hn.le he
  have h₂ := reduce_mono p (Nat.succ_le_of_lt hn) he
  have hl := (hv b hb a.valuation).mp (h₁.symm.trans ((hv a ha _).mpr le_rfl))
  have hu : ¬a.valuation + 1 ≤ b.valuation :=
    fun h => (Nat.not_succ_le_self _) ((hv a ha _).mp (h₂.trans ((hv b hb _).mpr h)))
  exact ⟨hb, by omega⟩

private theorem stratum_at (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) (x : Pair p) :
    ∃ n : ℕ, ∀ y, residue p n x = residue p n y → (x ∈ stratum p h k ↔ y ∈ stratum p h k) := by
  by_cases hx : disc p x = 0
  · refine ⟨k + conductorBound p + 1, fun y he => ⟨fun a => (a.2.1 hx).elim, fun b => ?_⟩⟩
    have hv := valuation_le_of_mem_stratum p h b
    exact ((order_preserved p b.2.1 (Nat.lt_succ_of_le hv) (disc_reduce p he.symm)).1 hx).elim
  obtain ⟨m, hm⟩ := hs x hx
  let n := max 6 (max m ((disc p x).valuation + 1))
  refine ⟨n, fun y he => ?_⟩
  obtain ⟨hy, hval⟩ := order_preserved p hx (show (disc p x).valuation < n by
    unfold n; omega) (disc_reduce p he)
  have ax := (exponent_spec p h (curve p x) (by rw [curve_delta, Ne, PadicInt.coe_eq_zero]; exact hx)).1
  have ay := (exponent_spec p h (curve p y) (by rw [curve_delta, Ne, PadicInt.coe_eq_zero]; exact hy)).1
  have hf := HasExponent.unique p (hm y hy (residue_mono p (by unfold n; omega) he) _ ax) ay
  have hprim := primitiveAt_iff p (show 6 ≤ n from le_max_left ..) he
  simp only [stratum, Set.mem_ofPred_eq, hprim, Ne, hx, hy, hval, hf]

theorem open_reduction_fiber (n : ℕ) (x : ℤ_[p]) :
    IsOpen {y | PadicInt.toZModPow n x = PadicInt.toZModPow n y} := by
  let r := (p : ℝ) ^ (-(n : ℤ))
  have hr : r ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hset : {y | PadicInt.toZModPow n x = PadicInt.toZModPow n y} = Metric.closedBall x r := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, r]
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero, eq_comm]
  rw [hset]
  exact IsUltrametricDist.isOpen_closedBall _ hr

private theorem open_residue (n : ℕ) (x : Pair p) :
    IsOpen {y | residue p n x = residue p n y} := by
  convert (open_reduction_fiber p n x.1).prod (open_reduction_fiber p n x.2) using 1
  ext y
  simp [residue, Prod.mk.injEq]

/-- One modulus for the whole fixed-k stratum, including its complement.
No uniformity in p or k is required for the fixed-q limit. -/
theorem stratum_congruence (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) :
    ∃ n : ℕ, ∀ x y, residue p n x = residue p n y →
      (x ∈ stratum p h k ↔ y ∈ stratum p h k) := by
  choose m hm using stratum_at p h hs k
  let U (x : Pair p) := {y | residue p (m x) x = residue p (m x) y}
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x => open_residue p (m x) x)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩)
  refine ⟨t.sup m, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact (hm z x hzx).symm.trans (hm z y (Eq.trans hzx (residue_mono p (Finset.le_sup hz) hxy)))

/-- The finite set of allowed residues for a CRT or Haar calculation. -/
theorem stratum_residues (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) :
    ∃ (n : ℕ) (S : Finset (ZMod (p ^ n) × ZMod (p ^ n))),
      ∀ x, x ∈ stratum p h k ↔ residue p n x ∈ S := by
  obtain ⟨n, hn⟩ := stratum_congruence p h hs k
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨n, (Set.toFinite (residue p n '' stratum p h k)).toFinset, fun x => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => (hn y x he).mp hy⟩

/-- The primitive part of the local ratio condition used in the row count.
The nonsingularity hypotheses in the congruence theorem are supplied by the box. -/
def primitiveRatioAtLeast (h : ArithmeticInput p) (k : ℕ) (x : Pair p) : Prop :=
  primitiveAt p x ∧ k + exponent p h (curve p x) ≤ (disc p x).valuation

/-- A fixed precision for conductor exponents on the high-discriminant locus
gives an additive precision loss independent of the ratio cutoff. -/
theorem primitiveRatioAtLeast_congruence (h : ArithmeticInput p) (hs : StabilityInput p)
    (T m : ℕ)
    (high : ∀ x y, primitiveAt p x → primitiveAt p y →
      disc p x ≠ 0 → disc p y ≠ 0 → T ≤ (disc p x).valuation →
      T ≤ (disc p y).valuation → residue p m x = residue p m y →
        exponent p h (curve p x) = exponent p h (curve p y)) :
    ∃ c : ℕ, 6 ≤ c ∧ ∀ k x y, disc p x ≠ 0 → disc p y ≠ 0 →
      residue p (k + c) x = residue p (k + c) y →
      (primitiveRatioAtLeast p h k x ↔ primitiveRatioAtLeast p h k y) := by
  choose n hn using stratum_congruence p h hs
  let c := 6 + m + conductorBound p + (Finset.range T).sup n
  refine ⟨c, by omega, fun k x y hx hy hxy => ?_⟩
  have hc : 6 ≤ k + c := by unfold c; omega
  have hprim := primitiveAt_iff p hc hxy
  by_cases hpx : primitiveAt p x
  · have hpy := hprim.mp hpx
    simp only [primitiveRatioAtLeast, hpx, hpy, true_and]
    have hdisc := disc_reduce p hxy
    have hbound (z : Pair p) (hz : disc p z ≠ 0) : exponent p h (curve p z) ≤ conductorBound p :=
      (exponent_spec p h _ (by rwa [curve_delta, Ne, PadicInt.coe_eq_zero])).2
    by_cases hvx : (disc p x).valuation < k + c
    · obtain ⟨_, hval⟩ := order_preserved p hx hvx hdisc
      by_cases hhigh : T ≤ (disc p x).valuation
      · rw [high x y hpx hpy hx hy hhigh (hval ▸ hhigh)
          (residue_mono p (by unfold c; omega) hxy), hval]
      · have he := exponent_le_disc p h hx
        let j := (disc p x).valuation - exponent p h (curve p x)
        have hj : j < T := (Nat.sub_le _ _).trans_lt (lt_of_not_ge hhigh)
        have hmem : x ∈ stratum p h j := ⟨hpx, hx, (Nat.sub_add_cancel he).symm⟩
        have hn' : n j ≤ k + c := by
          have := Finset.le_sup (f := n) (Finset.mem_range.mpr hj)
          unfold c
          omega
        have hymem := (hn j x y (residue_mono p hn' hxy)).mp hmem
        have hxm := hmem.2.2
        have hym := hymem.2.2
        omega
    · have hvy : k + c ≤ (disc p y).valuation := by
        by_contra! hsmall
        exact hvx ((order_preserved p hy hsmall hdisc.symm).2 ▸ hsmall)
      have hcx := hbound x hx
      have hcy := hbound y hy
      unfold c at *
      omega
  · have hpy : ¬ primitiveAt p y := fun he => hpx (hprim.mpr he)
    simp [primitiveRatioAtLeast, hpx, hpy]

theorem stratum_clopen (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) :
    IsClopen (stratum p h k) := by
  obtain ⟨n, hn⟩ := stratum_congruence p h hs k
  constructor
  · rw [← isOpen_compl_iff]
    exact isOpen_iff_forall_mem_open.mpr fun x hx =>
      ⟨_, fun y he hy => hx ((hn x y he).mpr hy), open_residue p n x, rfl⟩
  · exact isOpen_iff_forall_mem_open.mpr fun x hx =>
      ⟨_, fun y he => (hn x y he).mp hx, open_residue p n x, rfl⟩

def ofModel (E : ShortModel) : Pair p := (E.A, E.B)

theorem disc_ofModel (E : ShortModel) :
    disc p (ofModel p E) = (E.equationDiscriminant : ℤ_[p]) := by
  simp [disc, ofModel, ShortModel.equationDiscriminant, ShortModel.F]

theorem curve_ofModel (E : ShortModel) : curve p (ofModel p E) = E.padicCurve p := by
  simp [curve, ofModel, ShortModel.padicCurve]

open PrimitiveModel

/-- The very same local sets govern Haar probability and the integer q-fibres. -/
theorem ofModel_mem_stratum_iff (h : ArithmeticInputs) (E : PrimitiveModel) (k : ℕ) :
    ofModel p E.val ∈ stratum p (h p) k ↔
      (discriminantRatio (conductor h ∘ classOf) E).factorization p = k := by
  have hp : primitiveAt p (ofModel p E.val) := by
    simpa only [primitiveAt, ofModel, PadicInt.pow_p_dvd_int_iff] using
      E.property.1 p (Fact.out : p.Prime)
  have hd : disc p (ofModel p E.val) ≠ 0 := by
    rw [disc_ofModel, Int.cast_ne_zero, ShortModel.equationDiscriminant]
    exact mul_ne_zero (by decide) E.property.2
  have hv : (disc p (ofModel p E.val)).valuation =
      E.val.equationDiscriminant.natAbs.factorization p := by
    rw [Nat.factorization_def _ (Fact.out : p.Prime), disc_ofModel]
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_intCast, Padic.valuation_intCast]
    rfl
  rw [stratum, Set.mem_ofPred_eq, and_iff_right hp, and_iff_right hd, hv, curve_ofModel,
    ratio_factorization, Nat.sub_eq_iff_eq_add (localIndex_le h E p), localIndex_eq]

/-- The positivity hypothesis is essential since Lean's factorization of 0 has empty support. -/
theorem ratio_eq_iff_strata (h : ArithmeticInputs) (E : PrimitiveModel) {q : ℕ} (hq : 0 < q) :
    discriminantRatio (conductor h ∘ classOf) E = q ↔
      ∀ (r : ℕ) [Fact r.Prime], ofModel r E.val ∈ stratum r (h r) (q.factorization r) := by
  constructor
  · intro he r hr
    rw [ofModel_mem_stratum_iff, he]
  · intro hs
    refine Nat.eq_of_factorization_eq
      (discriminantRatio_pos (conductor h ∘ classOf) E (conductor_dvd h E)).ne' hq.ne' ?_
    intro r
    by_cases hr : r.Prime
    · let : Fact r.Prime := ⟨hr⟩
      exact (ofModel_mem_stratum_iff r h E _).mp (hs r)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr, Nat.factorization_eq_zero_of_not_prime _ hr]

end Conductor.Local
