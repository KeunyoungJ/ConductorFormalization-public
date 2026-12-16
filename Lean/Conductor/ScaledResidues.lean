module

public import Conductor.CongruenceCover
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Counting congruence classes after prescribed powers of a prime have been removed
from the two coefficients. The two coordinates can have different precisions. -/

@[expose] public noncomputable section

open scoped Classical

namespace Conductor

/-- At most M/m lifts of each allowed residue modulo m among residues modulo M. -/
theorem card_lifts_le {m M : ℕ} [NeZero m] [NeZero M] (h : m ∣ M)
    (S : Finset (ZMod m)) :
    (Finset.univ.filter fun z : ZMod M => ZMod.castHom h (ZMod m) z ∈ S).card ≤
      S.card * (M / m) := by
  obtain ⟨d, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (NeZero.pos m)]
  let r := ZMod.castHom (dvd_mul_right m d) (ZMod m)
  let U := Finset.range d
  change (Finset.univ.filter fun z : ZMod (m * d) => r z ∈ S).card ≤ _
  have hc := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun z : ZMod (m * d) => r z ∈ S) (t := S ×ˢ U)
    (fun z => (r z, z.val / m))
    (by
      intro z hz
      refine Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_range.mpr ?_⟩
      exact (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (z.val_lt.trans_le (mul_comm m d).le))
    (by
      intro x _ y _ he
      have hm (a : ZMod (m * d)) : (r a).val = a.val % m := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
        exact ZMod.val_natCast _ _
      have hr := congrArg (ZMod.val ∘ Prod.fst) he
      change (r x).val = (r y).val at hr
      rw [hm, hm] at hr
      exact ZMod.val_injective _ ((Nat.mod_add_div x.val m).symm.trans
        ((congrArg₂ (· + ·) hr (congrArg (m * ·) (congrArg Prod.snd he))).trans
          (Nat.mod_add_div y.val m))))
  rwa [Finset.card_product, Finset.card_range] at hc

private theorem cast_scaled_int {p N d : ℕ} (hp : p ≠ 0) (hd : d ≤ N) (z : ℤ) :
    (((p : ZMod (p ^ N)) ^ d) * ((z : ZMod (p ^ (N-d))).val : ZMod (p ^ N))) =
      ((p : ℤ) ^ d * z : ℤ) := by
  let : NeZero (p ^ (N - d)) := ⟨pow_ne_zero _ hp⟩
  have hmod : ((p : ℤ) ^ (N-d)) ∣ z - ((z : ZMod (p ^ (N-d))).val : ℤ) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp
  have he := mul_dvd_mul_left ((p : ℤ)^d) hmod
  rw [← pow_add, Nat.add_sub_of_le hd, mul_sub, ← Nat.cast_pow,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  simpa [Int.cast_mul, Int.cast_pow] using he

/-- A box of coefficient pairs divisible by p^a and p^b respectively. -/
theorem exists_divisible_pair_cover {p N a b : ℕ} (hp : p.Prime) (ha : a ≤ N) (hb : b ≤ N) :
    ∃ S : Finset (ZMod (p ^ N) × ZMod (p ^ N)),
      S.card ≤ p ^ ((N-a) + (N-b)) ∧
      ∀ x y : ℤ, (p : ℤ)^a ∣ x → (p : ℤ)^b ∣ y →
        ((x : ZMod (p ^ N)), (y : ZMod (p ^ N))) ∈ S := by
  let : NeZero (p^(N-a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p^(N-b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f (z : ZMod (p^(N-a)) × ZMod (p^(N-b))) : ZMod (p^N) × ZMod (p^N) :=
    ((p : ZMod (p^N))^a * z.1.val, (p : ZMod (p^N))^b * z.2.val)
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
  · simp [pow_add]
  · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact Finset.mem_image.mpr ⟨((u : ZMod (p^(N-a))), (v : ZMod (p^(N-b)))),
      Finset.mem_univ _, Prod.ext (cast_scaled_int hp.ne_zero ha u) (cast_scaled_int hp.ne_zero hb v)⟩

/-- If a unit root exists, all unit roots lie over at most two residues at precision
n for odd p and n-1 for p=2. This statement allows roots lifted to any modulus p^s. -/
private theorem card_unit_squares {p n s : ℕ} (hp : p.Prime) (hns : n ≤ s)
    (c d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (Finset.univ.filter fun x : ZMod (p ^ s) =>
      ¬ (p : ℤ) ∣ (x.val : ℤ) ∧ (p : ℤ)^n ∣ c + d * (x.val : ℤ)^2).card ≤
        2 * p ^ (s - (n - if p=2 then 1 else 0)) := by
  let : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let r := n - if p = 2 then 1 else 0
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let T := Finset.univ.filter fun x : ZMod (p ^ s) =>
    ¬ (p : ℤ) ∣ (x.val : ℤ) ∧ (p : ℤ)^n ∣ c + d * (x.val : ℤ)^2
  change T.card ≤ 2 * p ^ (s-r)
  by_cases he : T.Nonempty
  · obtain ⟨x, hx⟩ := he
    have hrs : r ≤ s := (Nat.sub_le ..).trans hns
    let hdiv := pow_dvd_pow p hrs
    let red := ZMod.castHom hdiv (ZMod (p ^ r))
    let B : Finset (ZMod (p^r)) := {red x, -red x}
    have hsub : T ⊆ Finset.univ.filter (fun y => red y ∈ B) := by
      intro y hy
      obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
      have he : (p : ℤ)^n ∣ d * ((y.val : ℤ)^2 - (x.val : ℤ)^2) := by
        convert dvd_sub hy2 hx2 using 1
        ring
      have hsq := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left n hd he
      have hadd : (p : ℤ)^r ∣ (y.val : ℤ) - x.val ∨ (p : ℤ)^r ∣ (y.val : ℤ) + x.val := by
        by_cases h2 : p = 2
        · subst p
          simpa [r] using dyadic_square_eq_or_eq_neg n x.val y.val hx1 hy1 hsq
        · simpa [r, h2] using unit_square_eq_or_eq_neg hp h2 x.val y.val hx1 hsq
      have hcast (z : ZMod (p^s)) : ((z.val : ℤ) : ZMod (p^r)) = red z := by
        rw [Int.cast_natCast, ← map_natCast red, ZMod.natCast_zmod_val]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hadd with h | h
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast,
          hcast, sub_eq_zero] at h
        simp [B, h]
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hcast,
          hcast, add_eq_zero_iff_eq_neg] at h
        simp [B, h]
    have heq : p ^ s / p ^ r = p ^ (s-r) := by
      conv_lhs => rw [← Nat.add_sub_of_le hrs, pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    exact (Finset.card_le_card hsub).trans ((card_lifts_le hdiv B).trans
      (by rw [heq]; exact Nat.mul_le_mul_right _ Finset.card_le_two))
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Count the scaled pairs p^a*x,p^b*y at precision N when y is a unit and
c*x³+d*y² vanishes to precision n. -/
theorem exists_scaled_square_cover {p N a b n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (ha : n ≤ N-a) (hb : n ≤ N-b) (c d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    ∃ S : Finset (ZMod (p ^ N) × ZMod (p ^ N)),
      S.card ≤ 2 * p ^ (N-a + (N-b - (n - if p=2 then 1 else 0))) ∧
      ∀ x y : ℤ, ¬ (p : ℤ) ∣ y → (p : ℤ)^n ∣ c*x^3 + d*y^2 →
        ((((p : ℤ)^a*x : ℤ) : ZMod (p ^ N)), (((p : ℤ)^b*y : ℤ) : ZMod (p ^ N))) ∈ S := by
  let : NeZero (p^(N-a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p^(N-b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let X := ZMod (p^(N-a))
  let Y := ZMod (p^(N-b))
  let T : Finset (X × Y) := Finset.univ.filter fun z =>
    ¬ (p : ℤ) ∣ (z.2.val : ℤ) ∧
      (p : ℤ)^n ∣ c*(z.1.val : ℤ)^3 + d*(z.2.val : ℤ)^2
  let f (z : X × Y) : ZMod (p^N) × ZMod (p^N) :=
    ((p : ZMod (p^N))^a * z.1.val, (p : ZMod (p^N))^b * z.2.val)
  refine ⟨T.image f, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (s := T) (f := Prod.fst) (t := Finset.univ) (by simp)]
    let K := 2 * p ^ (N-b - (n - if p=2 then 1 else 0))
    calc
      _ ≤ ∑ x : X, K := by
        apply Finset.sum_le_sum
        intro x _
        let U : Finset Y := Finset.univ.filter fun y =>
          ¬ (p : ℤ) ∣ (y.val : ℤ) ∧ (p : ℤ)^n ∣ c*(x.val : ℤ)^3 + d*(y.val : ℤ)^2
        refine (Finset.card_le_card_of_injOn (t := U) Prod.snd ?_ ?_).trans
          (card_unit_squares hp hb (c*(x.val : ℤ)^3) d hd)
        · intro z hz
          obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ (Finset.mem_filter.mp h1).2⟩
        · intro z hz w hw he
          exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm) he
      _ = _ := by simp [K, X, pow_add]; ac_rfl
  · intro x y hy hz
    have congr (v : ℤ) (s : ℕ) (hs : n ≤ s) :
        ((v : ZMod (p^s)).val : ℤ) ≡ v [ZMOD (p : ℤ)^n] := by
      let : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have he : ((v : ZMod (p^s)).val : ℤ) ≡ v [ZMOD ((p^s : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
      rw [Nat.cast_pow] at he
      exact he.of_dvd (pow_dvd_pow _ hs)
    have hx := congr x (N-a) ha
    have hy' := congr y (N-b) hb
    have hy₁ : ¬ (p : ℤ) ∣ ((y : ZMod (p^(N-b))).val : ℤ) := by
      intro he
      exact hy (Int.modEq_zero_iff_dvd.mp
        ((hy'.of_dvd (dvd_pow_self _ hn.ne')).symm.trans he.modEq_zero_int))
    have hz' := ((Int.ModEq.mul_left c (hx.pow 3)).add
      (Int.ModEq.mul_left d (hy'.pow 2))).trans hz.modEq_zero_int
    exact Finset.mem_image.mpr ⟨((x : X), (y : Y)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁, Int.modEq_zero_iff_dvd.mp hz'⟩,
      Prod.ext (cast_scaled_int hp.ne_zero (by omega) x) (cast_scaled_int hp.ne_zero (by omega) y)⟩

namespace PrimitiveModel

private theorem int_pow_dvd_iff {p j : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    (p : ℤ)^j ∣ z ↔ j ≤ z.natAbs.factorization p := by
  rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)]

private theorem exists_unit_part {p j : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hv : z.natAbs.factorization p = j) :
    ∃ u : ℤ, z = (p : ℤ)^j*u ∧ ¬ (p : ℤ) ∣ u := by
  obtain ⟨u, hu⟩ := (int_pow_dvd_iff hp hz).mpr hv.ge
  refine ⟨u, hu, fun h => ?_⟩
  have he := mul_dvd_mul_left ((p : ℤ)^j) h
  rw [← pow_succ, ← hu, int_pow_dvd_iff hp hz, hv] at he
  exact Nat.not_succ_le_self _ he

private theorem cancel_scaled_sum {p m w : ℕ} (hp : p.Prime) (hw : w ≤ m) {z : ℤ}
    (h : (p : ℤ)^m ∣ (p : ℤ)^w * z) : (p : ℤ)^(m-w) ∣ z := by
  have he : (p : ℤ)^w * (p : ℤ)^(m-w) = (p : ℤ)^m := by rw [← pow_add, Nat.add_sub_of_le hw]
  rw [← he, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))] at h
  exact h

/-- Complete tame prime-power cover in v2, Lemma 4.1, with bound 5p^(3k-1).
At k=1 the cover is the whole set of solutions of F=0 modulo p². -/
theorem exists_tame_cover (h : ArithmeticInputs) {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 0 < k) :
    ∃ S : Finset (ZMod (p ^ (2*k)) × ZMod (p ^ (2*k))),
      S.card ≤ 5 * p ^ (3*k-1) ∧
      (∀ E : PrimitiveModel, p^k ∣ discriminantRatio (conductor h ∘ classOf) E →
        ((E.val.A : ZMod (p^(2*k))), (E.val.B : ZMod (p^(2*k)))) ∈ S) ∧
      (∀ h₁ : k = 1,
        S = h₁.symm ▸ (letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
          discriminantResidues (p^2))) := by
  by_cases hk1 : k = 1
  · subst k
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact ⟨discriminantResidues (p^2),
      (card_discriminantResidues_sq hp hp5).trans (Nat.mul_le_mul_right _ (by decide)),
      fun E he => mem_discriminantResidues_of_prime_dvd_ratio h E hp hp5 (by simpa using he), fun _ => rfl⟩
  let : NeZero (p^(2*k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m := k+2
  let a := (m+2)/3
  let b := (m+1)/2
  have hN : m ≤ 2*k := by dsimp [m]; omega
  obtain ⟨U, hU, hUm⟩ := exists_divisible_pair_cover hp (N := 2*k) (a := a) (b := b)
    (by dsimp [a]; omega) (by dsimp [b]; omega)
  let U' := if m-1 ≤ a+b then U else ∅
  have hUc : U'.card ≤ p^(3*k-1) := by
    by_cases hu : m-1 ≤ a+b
    · rw [show U' = U from ite_eq_left hu]
      refine hU.trans (Nat.pow_le_pow_right hp.pos ?_)
      dsimp [m, a, b] at *
      omega
    · simp [U', hu]
  have h27 : ¬ (p : ℤ) ∣ 27 := by
    rw [show (27 : ℤ) = (27 : ℕ) by rfl, Int.natCast_dvd_natCast]
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow
      (show p ∣ (3 : ℕ)^3 from he))
    omega
  have hW : ∃ W : Finset (ZMod (p^(2*k)) × ZMod (p^(2*k))),
      W.card ≤ 2*p^(3*k-1) ∧
      ∀ x y : ℤ, 6 < m → ¬ (p : ℤ) ∣ y → (p : ℤ)^(m-6) ∣ 4*x^3+27*y^2 →
        ((((p : ℤ)^2*x : ℤ) : ZMod (p ^ (2*k))), (((p : ℤ)^3*y : ℤ) : ZMod (p ^ (2*k)))) ∈ W := by
    by_cases hm : 6 < m
    · obtain ⟨W, hW, hWm⟩ := exists_scaled_square_cover hp (N := 2*k) (a := 2) (b := 3)
        (n := m-6) (by omega) (by omega) (by omega) 4 27 h27
      refine ⟨W, hW.trans ?_, fun x y _ => hWm x y⟩
      rw [ite_eq_right (by omega : p ≠ 2), Nat.sub_zero]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by dsimp [m] at *; omega))
    · exact ⟨∅, by simp, fun _ _ hn => (hm hn).elim⟩
  obtain ⟨W, hW, hWm⟩ := hW
  let V := tameUnitCover p k hk
  have hV : V.card ≤ 2 * p^(3*k-1) := by
    have he := card_tameUnitCover hp hp5 hk
    rw [mul_assoc, ← pow_mul, ← pow_add, show k+1+(k-1)*2 = 3*k-1 by omega] at he
    exact he
  refine ⟨V ∪ (U' ∪ W), (Finset.card_union_le ..).trans
    (Nat.add_le_add hV ((Finset.card_union_le ..).trans (Nat.add_le_add hUc hW)) |>.trans (by ring_nf; rfl)),
    fun E hq => ?_, fun he => (hk1 he).elim⟩
  rcases tame_cover_divisibility h E hp hp5 hk hq with hu | ⟨ha, _, hk'⟩
  · exact Finset.mem_union_left _ (mem_tameUnitCover_of_prime_pow_dvd_ratio h E hp hp5 hk hu.1 hq)
  · have hf : (p : ℤ)^m ∣ E.val.F := hk'.resolve_left hk1
    by_cases ha' : (p : ℤ)^m ∣ 4*E.val.A^3
    · have hb' : (p : ℤ)^m ∣ 27*E.val.B^2 := by
        convert dvd_sub hf ha' using 1
        unfold ShortModel.F
        ring
      have ht := additive_separate_valuations E hp hp5 ha' hb'
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
        rw [show U' = U from ite_eq_left ht.2.2]
        exact hUm _ _ ht.1 ht.2.1))
    · obtain ⟨hA, hB⟩ := additive_cancellation_valuations E hp hp5 ha hf ha'
      have hA0 : E.val.A ≠ 0 := by intro he; simp [he] at hA
      have hB0 : E.val.B ≠ 0 := by intro he; simp [he] at hB
      obtain ⟨x, hx, _⟩ := exists_unit_part hp hA0 hA
      obtain ⟨y, hy, hyu⟩ := exists_unit_part hp hB0 hB
      have hm : 6 < m := by
        by_contra! hm
        apply ha'
        rw [hx, show 4 * ((p : ℤ)^2*x)^3 = (p : ℤ)^6 * (4*x^3) by ring]
        exact (pow_dvd_pow _ hm).trans (dvd_mul_right _ _)
      have hs := cancel_scaled_sum hp hm.le (z := 4*x^3+27*y^2) (by
        convert hf using 1
        rw [ShortModel.F, hx, hy]
        ring)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (by
        simpa only [hx, hy] using hWm x y hm hyu hs))

/-- The valuation pairs in the large-exponent branches at 2 and 3. Zero
coefficients are excluded by primitivity and the large discriminant valuation. -/
theorem wild_large_valuations (E : PrimitiveModel) {p m : ℕ}
    (hp23 : p = 2 ∨ p = 3) (hm : 13 < m) (hF : (p : ℤ)^m ∣ E.val.F) :
    E.val.A ≠ 0 ∧ E.val.B ≠ 0 ∧
      (if p = 2 then
        (E.val.A.natAbs.factorization p = 0 ∧ E.val.B.natAbs.factorization p = 1) ∨
        (E.val.A.natAbs.factorization p = 2 ∧ E.val.B.natAbs.factorization p = 4)
      else
        (E.val.A.natAbs.factorization p = 1 ∧ E.val.B.natAbs.factorization p = 0) ∨
        (E.val.A.natAbs.factorization p = 3 ∧ E.val.B.natAbs.factorization p = 3)) := by
  have hp : p.Prime := hp23.elim (fun he => he.symm ▸ Nat.prime_two) (fun he => he.symm ▸ Nat.prime_three)
  let A := E.val.A
  let B := E.val.B
  let a := A.natAbs.factorization p
  let b := B.natAbs.factorization p
  have hpr := E.property.1 p hp
  have h₄ : (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
    rw [show (4 : ℕ) = 2^2 by decide, Nat.prime_two.factorization_pow, Finsupp.single_apply]
    simp [eq_comm]
  have h₂₇ : (27 : ℕ).factorization p = if p = 3 then 3 else 0 := by
    rw [show (27 : ℕ) = 3^3 by decide, Nat.prime_three.factorization_pow, Finsupp.single_apply]
    simp [eq_comm]
  let u := (if p = 2 then 2 else 0) + 3*a
  let v := (if p = 3 then 3 else 0) + 2*b
  have hu (ha : A ≠ 0) : (4*A^3).natAbs.factorization p = u := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Nat.factorization_mul (by decide)
      (pow_ne_zero _ (Int.natAbs_ne_zero.mpr ha)), Nat.factorization_pow, Finsupp.coe_add,
      Pi.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (· + 3*a) h₄
  have hv (hb : B ≠ 0) : (27*B^2).natAbs.factorization p = v := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Nat.factorization_mul (by decide)
      (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hb)), Nat.factorization_pow, Finsupp.coe_add,
      Pi.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (· + 2*b) h₂₇
  have hA : A ≠ 0 := by
    intro ha
    have hb : B ≠ 0 := fun he => E.property.2 (by change 4*A^3+27*B^2 = 0; simp [ha, he])
    have hzero : (p : ℤ)^4 ∣ A := ha ▸ dvd_zero _
    have hb6 : b < 6 := lt_of_not_ge fun h => hpr ⟨hzero, (int_pow_dvd_iff hp hb).mpr h⟩
    have hdiv : (p : ℤ)^m ∣ 27*B^2 := by
      change (p : ℤ)^m ∣ 4*A^3 + 27*B^2 at hF
      simpa [ha] using hF
    have hs := (int_pow_dvd_iff hp (mul_ne_zero (by decide) (pow_ne_zero 2 hb))).mp hdiv
    rw [hv hb] at hs
    dsimp [v] at hs
    split at hs <;> omega
  have hB : B ≠ 0 := by
    intro hb
    have hzero : (p : ℤ)^6 ∣ B := hb ▸ dvd_zero _
    have ha4 : a < 4 := lt_of_not_ge fun h => hpr ⟨(int_pow_dvd_iff hp hA).mpr h, hzero⟩
    have hdiv : (p : ℤ)^m ∣ 4*A^3 := by
      change (p : ℤ)^m ∣ 4*A^3 + 27*B^2 at hF
      simpa [hb] using hF
    have hs := (int_pow_dvd_iff hp (mul_ne_zero (by decide) (pow_ne_zero 3 hA))).mp hdiv
    rw [hu hA] at hs
    dsimp [u] at hs
    split at hs <;> omega
  have hprim : ¬ (4 ≤ a ∧ 6 ≤ b) := fun ⟨ha,hb⟩ =>
    hpr ⟨(int_pow_dvd_iff hp hA).mpr ha, (int_pow_dvd_iff hp hB).mpr hb⟩
  have hlow : u < m ∨ v < m := by
    dsimp [u, v]
    split <;> split <;> omega
  have hmod (j : ℕ) (hj : j ≤ m) :
      j ≤ u ↔ j ≤ v := by
    have hF' := (pow_dvd_pow (p : ℤ) hj).trans hF
    change (p : ℤ)^j ∣ 4*A^3 + 27*B^2 at hF'
    have hU := int_pow_dvd_iff (j := j) hp (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) (pow_ne_zero 3 hA))
    have hV := int_pow_dvd_iff (j := j) hp (mul_ne_zero (by decide : (27 : ℤ) ≠ 0) (pow_ne_zero 2 hB))
    rw [hu hA] at hU
    rw [hv hB] at hV
    exact ⟨fun h => hV.mp (by simpa using dvd_sub hF' (hU.mpr h)),
      fun h => hU.mp (by simpa using dvd_sub hF' (hV.mpr h))⟩
  have huv : u = v := by
    rcases lt_trichotomy u v with h | h | h
    · have hm' : u + 1 ≤ m := by omega
      have := (hmod (u+1) hm').mpr (by omega)
      omega
    · exact h
    · have hm' : v + 1 ≤ m := by omega
      have := (hmod (v+1) hm').mp (by omega)
      omega
  refine ⟨hA, hB, ?_⟩
  change if p = 2 then (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 4) else
    (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 3)
  dsimp [u, v] at huv
  rcases hp23 with h | h
  · simp [h] at huv ⊢
    omega
  · simp [h] at huv ⊢
    omega

private theorem wild_branch_cover {p k m a b w : ℕ} (hp : p.Prime) (hk : 17 < k)
    (hm : k-4 ≤ m) (hm' : m ≤ k) (ha : a ≤ 4) (hb : b ≤ 6) (hw : w ≤ 9)
    (c d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (hform : ∀ x y : ℤ, 4*((p : ℤ)^a*x)^3 + 27*((p : ℤ)^b*y)^2 =
      (p : ℤ)^w * (c*x^3+d*y^2)) :
    ∃ S : Finset (ZMod (p^(2*k)) × ZMod (p^(2*k))),
      S.card ≤ 2*p^(3*k+14) ∧
      ∀ E : PrimitiveModel, E.val.A ≠ 0 → E.val.B ≠ 0 → (p : ℤ)^m ∣ E.val.F →
        E.val.A.natAbs.factorization p = a → E.val.B.natAbs.factorization p = b →
        ((E.val.A : ZMod (p^(2*k))), (E.val.B : ZMod (p^(2*k)))) ∈ S := by
  obtain ⟨S, hs, hs'⟩ := exists_scaled_square_cover hp (N := 2*k) (n := m-w) (a := a)
    (b := b) (by omega) (by omega) (by omega) c d hd
  refine ⟨S, hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos ?_)), ?_⟩
  · split <;> omega
  · intro E hA hB hF h₁ h₂
    obtain ⟨x, hx, _⟩ := exists_unit_part hp hA h₁
    obtain ⟨y, hy, hyu⟩ := exists_unit_part hp hB h₂
    have hF' := hF
    rw [ShortModel.F, hx, hy, hform] at hF'
    simpa only [hx, hy] using hs' x y hyu (cancel_scaled_sum hp (by omega) hF')

/-- Complete prime-power cover for p=2,3. A single constant p^17 works for every k. -/
theorem exists_wild_cover (h : ArithmeticInputs) {p k : ℕ}
    (hp23 : p = 2 ∨ p = 3) (hk : 0 < k) :
    ∃ S : Finset (ZMod (p ^ (2*k)) × ZMod (p ^ (2*k))),
      S.card ≤ p^17 * p^(3*k) ∧
      ∀ E : PrimitiveModel, p^k ∣ discriminantRatio (conductor h ∘ classOf) E →
        ((E.val.A : ZMod (p^(2*k))), (E.val.B : ZMod (p^(2*k)))) ∈ S := by
  have hp : p.Prime := hp23.elim (fun he => he.symm ▸ Nat.prime_two) (fun he => he.symm ▸ Nat.prime_three)
  let : NeZero (p^(2*k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hsmall : k ≤ 17
  · refine ⟨Finset.univ, ?_, fun _ _ => Finset.mem_univ _⟩
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hk' : 17 < k := by omega
  let m := k - if p = 2 then 4 else 0
  have hm : k-4 ≤ m := by dsimp [m]; split <;> omega
  have hm' : m ≤ k := Nat.sub_le ..
  have hex : ∃ S : Finset (ZMod (p^(2*k)) × ZMod (p^(2*k))), S.card ≤ 4*p^(3*k+14) ∧
      ∀ E : PrimitiveModel, (p : ℤ)^m ∣ E.val.F →
        ((E.val.A : ZMod (p^(2*k))), (E.val.B : ZMod (p^(2*k)))) ∈ S := by
    rcases hp23 with h2 | h3
    · subst p
      obtain ⟨U,hU,hUm⟩ := wild_branch_cover hp hk' hm hm' (a := 0) (b := 1) (w := 2)
        (by decide) (by decide) (by decide) 1 27 (by decide) (by intro x y; ring)
      obtain ⟨W,hW,hWm⟩ := wild_branch_cover hp hk' hm hm' (a := 2) (b := 4) (w := 8)
        (by decide) (by decide) (by decide) 1 27 (by decide) (by intro x y; ring)
      refine ⟨U ∪ W, (Finset.card_union_le ..).trans ((Nat.add_le_add hU hW).trans (by ring_nf; rfl)), ?_⟩
      intro E hF
      obtain ⟨hA,hB,hh⟩ := wild_large_valuations E (Or.inl rfl) (by omega) hF
      rcases (show (E.val.A.natAbs.factorization 2 = 0 ∧ E.val.B.natAbs.factorization 2 = 1) ∨
        (E.val.A.natAbs.factorization 2 = 2 ∧ E.val.B.natAbs.factorization 2 = 4) from by simpa using hh) with hi | hi
      · exact Finset.mem_union_left _ (hUm E hA hB hF hi.1 hi.2)
      · exact Finset.mem_union_right _ (hWm E hA hB hF hi.1 hi.2)
    · subst p
      obtain ⟨U,hU,hUm⟩ := wild_branch_cover hp hk' hm hm' (a := 1) (b := 0) (w := 3)
        (by decide) (by decide) (by decide) 4 1 (by decide) (by intro x y; ring)
      obtain ⟨W,hW,hWm⟩ := wild_branch_cover hp hk' hm hm' (a := 3) (b := 3) (w := 9)
        (by decide) (by decide) (by decide) 4 1 (by decide) (by intro x y; ring)
      refine ⟨U ∪ W, (Finset.card_union_le ..).trans ((Nat.add_le_add hU hW).trans (by ring_nf; rfl)), ?_⟩
      intro E hF
      obtain ⟨hA,hB,hh⟩ := wild_large_valuations E (Or.inr rfl) (by omega) hF
      rcases (show (E.val.A.natAbs.factorization 3 = 1 ∧ E.val.B.natAbs.factorization 3 = 0) ∨
        (E.val.A.natAbs.factorization 3 = 3 ∧ E.val.B.natAbs.factorization 3 = 3) from by simpa using hh) with hi | hi
      · exact Finset.mem_union_left _ (hUm E hA hB hF hi.1 hi.2)
      · exact Finset.mem_union_right _ (hWm E hA hB hF hi.1 hi.2)
  obtain ⟨S,hS,hSm⟩ := hex
  refine ⟨S, hS.trans ?_, fun E hq => hSm E (pow_dvd_F_of_prime_pow_dvd_ratio h E hp hq)⟩
  rw [add_comm (3*k) 14, pow_add, ← mul_assoc, show (17 : ℕ) = 3+14 by decide, pow_add]
  have hh := Nat.pow_le_pow_left hp.two_le 3
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^3).trans hh))

end PrimitiveModel
end Conductor
