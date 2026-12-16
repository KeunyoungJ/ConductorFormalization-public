module

public import Conductor.GlobalConductor
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Conductor.ContentValuation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Congruence conditions for the cover in v2, Lemma 4.1. -/

@[expose] public noncomputable section

open scoped Classical

namespace Conductor

/-- For an odd prime, a unit square determines its root up to sign modulo p^n. -/
theorem unit_square_eq_or_eq_neg {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x y : ℤ) (hx : ¬ (p : ℤ) ∣ x)
    (hxy : (p : ℤ) ^ n ∣ y ^ 2 - x ^ 2) :
    (p : ℤ) ^ n ∣ y - x ∨ (p : ℤ) ^ n ∣ y + x := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ^ n ∣ (y - x) * (y + x) := by
    convert hxy using 1
    ring
  by_cases hd : (p : ℤ) ∣ y - x
  · have hnd : ¬ (p : ℤ) ∣ y + x := by
      intro ha
      have he : y + x - (y - x) = 2 * x := by ring
      have hd' := dvd_sub ha hd
      rw [he] at hd'
      have hp' : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, Int.natCast_dvd_natCast]
        exact fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
      exact (hpz.dvd_mul.mp hd').elim hp' hx
    exact Or.inl (hpz.pow_dvd_of_dvd_mul_right n hnd hprod)
  · exact Or.inr (hpz.pow_dvd_of_dvd_mul_left n hd hprod)

/-- The analogous dyadic roots are determined up to sign modulo 2^(n-1).
There are two lifts per sign when n is positive. -/
theorem dyadic_square_eq_or_eq_neg (n : ℕ) (x y : ℤ)
    (hx : ¬ (2 : ℤ) ∣ x) (hy : ¬ (2 : ℤ) ∣ y)
    (hxy : (2 : ℤ) ^ n ∣ y ^ 2 - x ^ 2) :
    (2 : ℤ) ^ (n - 1) ∣ y - x ∨ (2 : ℤ) ^ (n - 1) ∣ y + x := by
  cases n with
  | zero => exact Or.inl (one_dvd _)
  | succ n =>
    have he (z : ℤ) (hz : ¬ (2 : ℤ) ∣ z) : z = 2 * (z / 2) + 1 := by omega
    let a := y / 2 - x / 2
    let b := y / 2 + x / 2 + 1
    have ha : y - x = 2 * a := by dsimp [a]; omega
    have hb : y + x = 2 * b := by dsimp [b]; omega
    have hc : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
      have := he x hx
      dsimp [a, b]
      omega
    have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    change (2 : ℤ) ^ n ∣ y - x ∨ (2 : ℤ) ^ n ∣ y + x
    cases n with
    | zero => exact Or.inl (one_dvd _)
    | succ n =>
      have hh : (2 : ℤ) ^ n ∣ a * b := by
        have hh' : (2 : ℤ) ^ (n + 1 + 1) ∣ (y - x) * (y + x) := by
          convert hxy using 1
          ring
        rw [ha, hb, show 2 * a * (2 * b) = (2 : ℤ) ^ 2 * (a * b) by ring,
          show n + 1 + 1 = 2 + n by omega, pow_add,
          mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ^ 2 ≠ 0)] at hh'
        exact hh'
      simp only [ha, hb, pow_succ', mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]
      by_cases ha₂ : (2 : ℤ) ∣ a
      · exact Or.inl (hp.pow_dvd_of_dvd_mul_right n (fun hb₂ => hc ⟨ha₂, hb₂⟩) hh)
      · exact Or.inr (hp.pow_dvd_of_dvd_mul_left n ha₂ hh)

section PrimePower

variable {p n : ℕ} (hp : p.Prime) (hn : 0 < n)

/-- Reduction modulo p detects units modulo p^n. -/
private def reducePrime (p n : ℕ) (hn : 0 < n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)

include hp in
private theorem unit_iff_reduce_ne_zero [NeZero (p ^ n)] (z : ZMod (p ^ n)) :
    IsUnit z ↔ reducePrime p n hn z ≠ 0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hn, Ne, ZMod.natCast_eq_zero_iff]

include hp hn in
private theorem square_eq_or_eq_neg [NeZero (p ^ n)] (hp2 : p ≠ 2)
    {x y : ZMod (p ^ n)} (hx : IsUnit x) (he : y ^ 2 = x ^ 2) :
    y = x ∨ y = -x := by
  let a : ℤ := x.val
  let b : ℤ := y.val
  have ha : (a : ZMod (p ^ n)) = x := by simp [a]
  have hb : (b : ZMod (p ^ n)) = y := by simp [b]
  have hd : ¬ (p : ℤ) ∣ a := by
    rw [show (p : ℤ) ∣ a ↔ p ∣ x.val from Int.natCast_dvd_natCast]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hn).mp
      (by rwa [ZMod.natCast_zmod_val])
  have hm : (p : ℤ) ^ n ∣ b ^ 2 - a ^ 2 := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
      Int.cast_pow, ha, hb, sub_eq_zero]
    exact he
  rcases unit_square_eq_or_eq_neg hp hp2 a b hd hm with h | h
  · left
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ha, hb,
      sub_eq_zero] at h
    exact h
  · right
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, ha, hb,
      add_eq_zero_iff_eq_neg] at h
    exact h

/-- The part of the cover where A is a unit, at the precision required by the polynomial. -/
def tameUnitResidues (p m : ℕ) : Finset (ZMod (p ^ m) × ZMod (p ^ m)) :=
  if h : p ^ m ≠ 0 then
    letI : NeZero (p ^ m) := ⟨h⟩
    Finset.univ.filter fun z => IsUnit z.1 ∧ 4 * z.1 ^ 3 + 27 * z.2 ^ 2 = 0
  else ∅

theorem mem_tameUnitResidues (hp : p.Prime) (x : ZMod (p ^ n) × ZMod (p ^ n)) :
    x ∈ tameUnitResidues p n ↔ IsUnit x.1 ∧ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0 := by
  unfold tameUnitResidues
  rw [dite_eq_left (pow_ne_zero _ hp.ne_zero)]
  simp

include hp hn in
theorem card_tameUnitResidues (hp5 : 5 ≤ p) : (tameUnitResidues p n).card ≤ 2 * p ^ n := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let S := tameUnitResidues p n
  have hun (a : ZMod (p ^ n)) (b : ZMod (p ^ n))
      (h : (a,b) ∈ S) : IsUnit b := by
    obtain ⟨ha, hab⟩ := (mem_tameUnitResidues hp (a,b)).mp h
    rw [unit_iff_reduce_ne_zero hp hn] at ha ⊢
    intro hb
    have he := congrArg (reducePrime p n hn) hab
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, hb, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at he
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = (4 : ℕ) by rfl, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => (by omega : ¬ p ≤ 4) (Nat.le_of_dvd (by decide) hd)
    exact (mul_ne_zero h4 (pow_ne_zero _ ha)) he
  have h27 : IsUnit (27 : ZMod (p ^ n)) := by
    rw [show (27 : ZMod (p ^ n)) = (27 : ℕ) by rfl, ZMod.isUnit_natCast_iff_not_dvd_pow hp hn]
    intro hd
    have hd' := hp.dvd_of_dvd_pow (show p ∣ (3 : ℕ) ^ 3 from hd)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd'
    omega
  rw [show tameUnitResidues p n = S from rfl,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  calc
    _ ≤ ∑ _a : ZMod (p ^ n), 2 := by
      apply Finset.sum_le_sum
      intro a _
      let T := S.filter fun z => z.1 = a
      change T.card ≤ 2
      by_cases hT : T.Nonempty
      · obtain ⟨⟨a₀,b₀⟩, h₀⟩ := hT
        obtain ⟨h₀S, ha⟩ := Finset.mem_filter.mp h₀
        change a₀ = a at ha
        subst a₀
        have hb₀ := hun a b₀ h₀S
        have he₀ := ((mem_tameUnitResidues hp _).mp h₀S).2
        refine (Finset.card_le_card (show T ⊆ {(a,b₀), (a,-b₀)} from ?_)).trans Finset.card_le_two
        rintro ⟨a', b⟩ hb
        obtain ⟨hbS, ha⟩ := Finset.mem_filter.mp hb
        change a' = a at ha
        subst a'
        have he := ((mem_tameUnitResidues hp _).mp hbS).2
        have he₂ : b ^ 2 = b₀ ^ 2 := by
          apply h27.mul_left_cancel
          exact add_left_cancel (he.trans he₀.symm)
        rcases square_eq_or_eq_neg hp hn (by omega) hb₀ he₂ with hh | hh
        · simp [hh]
        · simp [hh]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
    _ = _ := by simp [mul_comm]

end PrimePower

/-- Each pair modulo m has at most d² lifts to a pair modulo m*d. -/
theorem card_pair_lifts_le {m d : ℕ} [NeZero m] [NeZero (m * d)]
    (S : Finset (ZMod m × ZMod m)) :
    let r := ZMod.castHom (dvd_mul_right m d) (ZMod m)
    (Finset.univ.filter fun z : ZMod (m * d) × ZMod (m * d) =>
      (r z.1, r z.2) ∈ S).card ≤ S.card * d ^ 2 := by
  let r := ZMod.castHom (dvd_mul_right m d) (ZMod m)
  let T := Finset.univ.filter fun z : ZMod (m * d) × ZMod (m * d) => (r z.1, r z.2) ∈ S
  let U := Finset.range d
  have hcard := Finset.card_le_card_of_injOn
    (s := T) (t := S ×ˢ (U ×ˢ U)) (fun z => ((r z.1,r z.2), z.1.val / m, z.2.val / m))
    (by
      intro z hz
      refine Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by
          exact z.1.val_lt.trans_le (mul_comm m d).le))
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by
          exact z.2.val_lt.trans_le (mul_comm m d).le)))
    (by
      intro x _ y _ he
      have hi {a b : ZMod (m * d)} (ha : r a = r b) (hb : a.val / m = b.val / m) : a = b := by
        have hm (a : ZMod (m * d)) : (r a).val = a.val % m := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
          exact ZMod.val_natCast _ _
        have hr := congrArg ZMod.val ha
        rw [hm, hm] at hr
        exact ZMod.val_injective _ ((Nat.mod_add_div a.val m).symm.trans
          ((congrArg₂ (· + ·) hr (congrArg (m * ·) hb)).trans (Nat.mod_add_div b.val m)))
      exact Prod.ext (hi (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1) he))
        (hi (congrArg (fun z => z.1.2) he) (congrArg (fun z => z.2.2) he)))
  change T.card ≤ S.card * d ^ 2
  simpa [U, pow_two] using hcard

theorem card_pair_preimage_le {m M : ℕ} [NeZero m] [NeZero M] (h : m ∣ M)
    (S : Finset (ZMod m × ZMod m)) :
    let r := ZMod.castHom h (ZMod m)
    (Finset.univ.filter fun z : ZMod M × ZMod M => (r z.1, r z.2) ∈ S).card ≤
      S.card * (M / m) ^ 2 := by
  obtain ⟨d, rfl⟩ := h
  simpa [Nat.mul_div_cancel_left _ (NeZero.pos m)] using card_pair_lifts_le (d := d) S

/-- Unit-A part of the tame cover at the common modulus p^(2k). -/
def tameUnitCover (p k : ℕ) (hk : 0 < k) [NeZero (p ^ (2 * k))] :
    Finset (ZMod (p ^ (2 * k)) × ZMod (p ^ (2 * k))) :=
  let red := ZMod.castHom (pow_dvd_pow p (show k + 1 ≤ 2 * k by omega)) (ZMod (p ^ (k + 1)))
  Finset.univ.filter fun z => (red z.1, red z.2) ∈ tameUnitResidues p (k + 1)

theorem card_tameUnitCover {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    letI : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (tameUnitCover p k hk).card ≤ (2 * p ^ (k + 1)) * (p ^ (k - 1)) ^ 2 := by
  let : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd := pow_dvd_pow p (show k + 1 ≤ 2 * k by omega)
  have he : p ^ (2 * k) = p ^ (k + 1) * p ^ (k - 1) := by
    rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
  have hdiv : p ^ (2 * k) / p ^ (k + 1) = p ^ (k - 1) := by
    rw [he, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  exact (card_pair_preimage_le hd _).trans (by
    rw [hdiv]
    exact Nat.mul_le_mul_right _ (card_tameUnitResidues hp (by omega) hp5))

/-- The locus of the discriminant congruence, with no primitivity imposed. -/
def discriminantResidues (m : ℕ) [NeZero m] : Finset (ZMod m × ZMod m) :=
  Finset.univ.filter fun z => 4 * z.1 ^ 3 + 27 * z.2 ^ 2 = 0

private theorem zeroFiber_card_le {p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)] :
    (Finset.univ.filter fun z : ZMod (p ^ 2) => reducePrime p 2 (by decide) z = 0).card ≤ p := by
  let T := Finset.univ.filter fun z : ZMod (p ^ 2) => reducePrime p 2 (by decide) z = 0
  conv_rhs => rw [← Finset.card_range p]
  refine Finset.card_le_card_of_injOn (fun z => z.val / p) ?_ ?_
  · intro z _
    change z.val / p ∈ Finset.range p
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp.pos, ← pow_two]
    exact z.val_lt
  · intro x hx y hy he
    have hd (z : ZMod (p ^ 2)) (hz : z ∈ T) : p ∣ z.val := by
      have ho := (Finset.mem_filter.mp hz).2
      rwa [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at ho
    change x.val / p = y.val / p at he
    apply ZMod.val_injective _
    rw [← Nat.mul_div_cancel' (hd x hx), he, Nat.mul_div_cancel' (hd y hy)]

/-- The cover for the first power of a tame prime has at most 3p² classes modulo p². -/
theorem card_discriminantResidues_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    letI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (discriminantResidues (p ^ 2)).card ≤ 3 * p ^ 2 := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let T := Finset.univ.filter fun z : ZMod (p ^ 2) => reducePrime p 2 (by decide) z = 0
  let S := tameUnitResidues p 2
  refine (Finset.card_le_card (t := S ∪ T.product T) ?_).trans
    ((Finset.card_union_le S (T.product T)).trans ?_)
  · intro ⟨a,b⟩ hz
    have he := (Finset.mem_filter.mp hz).2
    by_cases ha : IsUnit a
    · exact Finset.mem_union_left _ ((mem_tameUnitResidues hp (a,b)).mpr ⟨ha, he⟩)
    · have ha' : reducePrime p 2 (by decide) a = 0 := by
        simpa only [unit_iff_reduce_ne_zero hp (by decide : 0 < 2), not_not] using ha
      have hb : reducePrime p 2 (by decide) b = 0 := by
        have he' := congrArg (reducePrime p 2 (by decide)) he
        change (reducePrime p 2 (by decide)) (4 * a ^ 3 + 27 * b ^ 2) = _ at he'
        simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, ha', zero_pow
          (by decide : 3 ≠ 0), mul_zero, zero_add] at he'
        have h27 : (27 : ZMod p) ≠ 0 := by
          rw [show (27 : ZMod p) = (27 : ℕ) by rfl, Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by decide : 0 < 3)
            (hp.dvd_of_dvd_pow (show p ∣ (3 : ℕ) ^ 3 from hd))
          omega
        by_contra! hne
        exact pow_ne_zero _ hne ((mul_eq_zero.mp he').resolve_left h27)
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
  · change S.card + (T ×ˢ T).card ≤ _
    rw [Finset.card_product]
    have hs := card_tameUnitResidues hp (n := 2) (by decide) hp5
    have ht : T.card ≤ p := zeroFiber_card_le hp
    calc
      _ ≤ 2 * p ^ 2 + p * p := Nat.add_le_add hs (Nat.mul_le_mul ht ht)
      _ = _ := by ring

namespace PrimitiveModel

/-- In the separate-vanishing branch the required coefficient divisibilities
consume at least m-1 digits. This includes the two coordinate axes. -/
theorem additive_separate_valuations (E : PrimitiveModel) {p m : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : (p : ℤ) ^ m ∣ 4 * E.val.A ^ 3) (hB : (p : ℤ) ^ m ∣ 27 * E.val.B ^ 2) :
    (p : ℤ) ^ ((m + 2) / 3) ∣ E.val.A ∧
      (p : ℤ) ^ ((m + 1) / 2) ∣ E.val.B ∧ m - 1 ≤ (m + 2) / 3 + (m + 1) / 2 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h₄ : ¬ (p : ℤ) ∣ (4 : ℤ) := by
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, Int.natCast_dvd_natCast]
    exact fun hd => (by omega : ¬ p ≤ 4) (Nat.le_of_dvd (by decide) hd)
  have h₂₇ : ¬ (p : ℤ) ∣ (27 : ℤ) := by
    rw [show (27 : ℤ) = (27 : ℕ) by rfl, Int.natCast_dvd_natCast]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3)
      (hp.dvd_of_dvd_pow (show p ∣ (3 : ℕ) ^ 3 from hd))
    omega
  have hv {z : ℤ} (hz : z ≠ 0) (j : ℕ) :
      (p : ℤ) ^ j ∣ z ↔ j ≤ z.natAbs.factorization p := by
    rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)
  have hA' : (p : ℤ) ^ ((m + 2) / 3) ∣ E.val.A := by
    by_cases hz : E.val.A = 0
    · simp [hz]
    have h := (hv (pow_ne_zero 3 hz) m).mp (hpz.pow_dvd_of_dvd_mul_left m h₄ hA)
    rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    exact (hv hz _).mpr (by omega)
  have hB' : (p : ℤ) ^ ((m + 1) / 2) ∣ E.val.B := by
    by_cases hz : E.val.B = 0
    · simp [hz]
    have h := (hv (pow_ne_zero 2 hz) m).mp (hpz.pow_dvd_of_dvd_mul_left m h₂₇ hB)
    rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    exact (hv hz _).mpr (by omega)
  have hm : m ≤ 10 := by
    by_contra! hm
    exact E.property.1 p hp
      ⟨(pow_dvd_pow _ (show 4 ≤ (m + 2) / 3 by omega)).trans hA',
       (pow_dvd_pow _ (show 6 ≤ (m + 1) / 2 by omega)).trans hB'⟩
  exact ⟨hA', hB', by omega⟩

/-- When the two monomials do not vanish separately modulo p^m at a tame
additive prime, cancellation can only occur at valuations (2,3). -/
theorem additive_cancellation_valuations (E : PrimitiveModel) {p m : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hA : (p : ℤ) ∣ E.val.A)
    (hF : (p : ℤ) ^ m ∣ E.val.F) (h₀ : ¬ (p : ℤ) ^ m ∣ 4 * E.val.A ^ 3) :
    E.val.A.natAbs.factorization p = 2 ∧ E.val.B.natAbs.factorization p = 3 := by
  let A := 4 * E.val.A ^ 3
  let B := 27 * E.val.B ^ 2
  change (p : ℤ) ^ m ∣ A + B at hF
  change ¬ (p : ℤ) ^ m ∣ A at h₀
  have hA0 : A ≠ 0 := fun he => h₀ (he ▸ dvd_zero _)
  have hB0 : B ≠ 0 := by
    intro he
    exact h₀ (by simpa [he] using hF)
  have hnA : E.val.A ≠ 0 := fun he => hA0 (by simp [A, he])
  have hnB : E.val.B ≠ 0 := fun he => hB0 (by simp [B, he])
  have hv {z : ℤ} (hz : z ≠ 0) (j : ℕ) :
      (p : ℤ) ^ j ∣ z ↔ j ≤ z.natAbs.factorization p := by
    rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)
  let a := A.natAbs.factorization p
  let b := B.natAbs.factorization p
  have ham : a < m := lt_of_not_ge ((hv hA0 m).not.mp h₀)
  have divSum (j : ℕ) (hj : j ≤ m) : (p : ℤ) ^ j ∣ A + B :=
    (pow_dvd_pow _ hj).trans hF
  have hab : a ≤ b := (hv hB0 a).mp (by
    simpa using dvd_sub (divSum a ham.le) ((hv hA0 a).mpr le_rfl))
  have hba : b ≤ a := by
    by_contra! hlt
    have hD := dvd_sub (divSum (a + 1) (by omega)) ((hv hB0 (a+1)).mpr hlt)
    exact Nat.not_succ_le_self a ((hv hA0 (a+1)).mp (by simpa using hD))
  have he : (4 * E.val.A.natAbs ^ 3).factorization p =
      (27 * E.val.B.natAbs ^ 2).factorization p := by
    simpa [a, b, A, B, Int.natAbs_mul, Int.natAbs_pow] using le_antisymm hab hba
  have hall := E.val.factorization_eq_of_equal_monomial_factorizations E.property.1 hnA hnB hp hp5 he
  have ha : 1 ≤ E.val.A.natAbs.factorization p :=
    (hv hnA 1).mp (by simpa only [pow_one] using hA)
  rcases hall with h | h
  · omega
  · exact h

/-- The 2 and 3 parts of the cover use the equation discriminant. The factor 16
costs four digits at 2 and costs none at 3. -/
theorem pow_dvd_F_of_prime_pow_dvd_ratio (h : ArithmeticInputs) (E : PrimitiveModel)
    {p k : ℕ} (hp : p.Prime)
    (hq : p ^ k ∣ discriminantRatio (conductor h ∘ classOf) E) :
    (p : ℤ) ^ (k - if p = 2 then 4 else 0) ∣ E.val.F := by
  have hF0 : E.val.F.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr E.property.2
  have hpos := (discriminantRatio_pos (conductor h ∘ classOf) E (conductor_dvd h E)).ne'
  have he := (hp.pow_dvd_iff_le_factorization hpos).mp hq
  rw [ratio_factorization] at he
  have h₁₆ : (16 : ℕ).factorization p = if p = 2 then 4 else 0 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.prime_two.factorization_pow, Finsupp.single_apply]
    by_cases he : p = 2 <;> simp [he, eq_comm]
  rw [ShortModel.equationDiscriminant, Int.natAbs_mul,
    show (-16 : ℤ).natAbs = 16 by decide,
    Nat.factorization_mul (by decide) hF0, Finsupp.coe_add, Pi.add_apply, h₁₆] at he
  rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    hp.pow_dvd_iff_le_factorization hF0]
  omega

/-- Failure of primitivity at a prime is contained in the same square-divisibility
locus used to bound the missing-prime contribution to the fixed-q limit. -/
theorem sq_dvd_F_of_not_primitiveAt (E : ShortModel) {p : ℕ}
    (hA : (p : ℤ) ^ 4 ∣ E.A) (hB : (p : ℤ) ^ 6 ∣ E.B) :
    (p : ℤ) ^ 2 ∣ E.F := by
  have a := (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 4)).trans hA
  have b := (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 6)).trans hB
  exact dvd_add (dvd_mul_of_dvd_right (a.trans (dvd_pow_self _ (by decide))) _)
    (dvd_mul_of_dvd_right (b.trans (dvd_pow_self _ (by decide))) _)

theorem mem_discriminantResidues_of_prime_dvd_ratio (h : ArithmeticInputs) (E : PrimitiveModel)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : p ∣ discriminantRatio (conductor h ∘ classOf) E) :
    letI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ((E.val.A : ZMod (p ^ 2)), (E.val.B : ZMod (p ^ 2))) ∈ discriminantResidues (p ^ 2) := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd := sq_dvd_F_of_dvd_ratio (conductor h ∘ classOf) E hp hp5 (conductor_dvd h E) hq
    (prime_dvd_conductor h E hp hp5)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ShortModel.F] using hd⟩

/-- The tame branches of the cover before counting the residue classes. -/
theorem tame_cover_divisibility (h : ArithmeticInputs) (E : PrimitiveModel)
    {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hq : p ^ k ∣ discriminantRatio (conductor h ∘ classOf) E) :
    (¬ (p : ℤ) ∣ E.val.A ∧ (p : ℤ) ^ (k + 1) ∣ E.val.F) ∨
      ((p : ℤ) ∣ E.val.A ∧ (p : ℤ) ∣ E.val.B ∧
        (k = 1 ∨ (p : ℤ) ^ (k + 2) ∣ E.val.F)) := by
  have hN := conductor_dvd h E
  have hpq : p ∣ discriminantRatio (conductor h ∘ classOf) E :=
    (dvd_pow_self p hk.ne').trans hq
  have hF2 := sq_dvd_F_of_dvd_ratio (conductor h ∘ classOf) E hp hp5 hN hpq
    (prime_dvd_conductor h E hp hp5)
  have hF : (p : ℤ) ∣ E.val.F := (dvd_pow_self _ (by decide)).trans hF2
  by_cases hA : (p : ℤ) ∣ E.val.A
  · let : Fact p.Prime := ⟨hp⟩
    have hB := E.val.dvd_B_of_dvd_F_of_dvd_A p hp5 hF hA
    exact Or.inr ⟨hA, hB, Or.inr (pow_dvd_F_of_dvd_ratio_and_conductor _ E hp hp5 hN hq
      (sq_dvd_conductor h E p hp hp5 hA hB))⟩
  · exact Or.inl ⟨hA, pow_dvd_F_of_dvd_ratio_and_conductor _ E hp hp5 hN hq
      (by simpa only [pow_one, Function.comp_apply] using prime_dvd_conductor h E hp hp5 hF)⟩

theorem mem_tameUnitCover_of_prime_pow_dvd_ratio (h : ArithmeticInputs) (E : PrimitiveModel)
    {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hA : ¬ (p : ℤ) ∣ E.val.A)
    (hq : p ^ k ∣ discriminantRatio (conductor h ∘ classOf) E) :
    letI : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ((E.val.A : ZMod (p ^ (2 * k))), (E.val.B : ZMod (p ^ (2 * k)))) ∈ tameUnitCover p k hk := by
  let : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdiv : (p : ℤ) ^ (k + 1) ∣ E.val.F := (tame_cover_divisibility h E hp hp5 hk hq).elim
    And.right (fun hh => (hA hh.1).elim)
  have hunit : IsUnit (E.val.A : ZMod (p ^ (k + 1))) := by
    rw [unit_iff_reduce_ne_zero hp (by omega : 0 < k + 1), map_intCast, Ne,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hA
  have hd : (E.val.F : ZMod (p ^ (k + 1))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hdiv
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [map_intCast]
  exact (mem_tameUnitResidues hp _).mpr ⟨hunit, by simpa [ShortModel.F] using hd⟩

end PrimitiveModel
end Conductor
