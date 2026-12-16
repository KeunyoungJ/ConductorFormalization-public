module

public import Conductor.NormFiber
public import Conductor.ScaledResidues
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace Conductor.NormFiber

open scoped Classical

private theorem squareCongruence {d : ℤ} {p n : ℕ} [NeZero (p^n)]
    {z : ZMod (p^n)} (hz : z ∈ roots d (p^n)) :
    (p:ℤ)^n ∣ (z.val:ℤ)^2 - d := by
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using sub_eq_zero.mpr (Finset.mem_filter.mp hz).2

private theorem unit_of_root {d : ℤ} {p n : ℕ} (hn : 0 < n) [NeZero (p^n)]
    (hd : ¬(p:ℤ) ∣ d) {z : ZMod (p^n)} (hz : z ∈ roots d (p^n)) :
    ¬ (p:ℤ) ∣ (z.val:ℤ) := by
  intro h
  have hh := (dvd_pow_self (p:ℤ) hn.ne').trans (squareCongruence hz)
  exact hd ((sub_sub_cancel ((z.val:ℤ)^2) d) ▸ dvd_sub
    (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) hh)

private theorem square_diff {d : ℤ} {p n : ℕ} [NeZero (p^n)] {x y : ZMod (p^n)}
    (hx : x ∈ roots d (p^n)) (hy : y ∈ roots d (p^n)) :
    (p:ℤ)^n ∣ (y.val:ℤ)^2 - (x.val:ℤ)^2 := by
  have h := dvd_sub (squareCongruence hy) (squareCongruence hx)
  rwa [sub_sub_sub_cancel_right] at h

/-- In the nonunit case a squarefree right side gives either the sole
zero root modulo p, or no roots modulo p^n for n ≥ 2. -/
private theorem card_nonunit {d : ℤ} {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    [NeZero (p^n)] (hd : Squarefree d) (hpd : (p:ℤ) ∣ d) :
    (roots d (p^n)).card ≤ 1 := by
  have hzdiv (z : ZMod (p^n)) (hz : z ∈ roots d (p^n)) : (p:ℤ) ∣ (z.val:ℤ) := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    exact (sub_add_cancel ((z.val:ℤ)^2) d) ▸ dvd_add
      ((dvd_pow_self (p:ℤ) hn.ne').trans (squareCongruence hz)) hpd
  by_cases he : n = 1
  · subst n
    have hz0 (z : ZMod (p^1)) (hz : z ∈ roots d (p^1)) : z = 0 := by
      rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]
      simpa only [pow_one] using Int.natCast_dvd_natCast.mp (hzdiv z hz)
    exact (Finset.card_le_card (t := {0}) (fun z hz => Finset.mem_singleton.mpr (hz0 z hz))).trans
      (by simp)
  · have hn2 : 2 ≤ n := by omega
    have hempty : roots d (p^n) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      exact (Int.squarefree_iff_prime_sq_not_dvd.mp hd p hp)
        ((sub_sub_cancel ((z.val:ℤ)^2) d) ▸ dvd_sub (pow_dvd_pow_of_dvd (hzdiv z hz) 2)
          ((pow_dvd_pow (p:ℤ) hn2).trans (squareCongruence hz)))
    simp [hempty]

theorem roots_prime_pow {d : ℤ} {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    [NeZero (p^n)] (hd : Squarefree d) :
    (roots d (p^n)).card ≤ if p = 2 then 4 else 2 := by
  by_cases hpd : (p:ℤ) ∣ d
  · exact (card_nonunit hp hn hd hpd).trans (by split <;> decide)
  rcases (roots d (p^n)).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,Finset.card_empty]
    split <;> decide
  by_cases hp2 : p = 2
  · subst p
    rw [ite_eq_left rfl]
    let m := 2^(n-1)
    have hm : m ∣ 2^n := pow_dvd_pow _ (Nat.sub_le ..)
    let : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
    let R := ZMod.castHom hm (ZMod m)
    let T : Finset (ZMod m) := {R x,-R x}
    have hT : T.card ≤ 2 := Finset.card_le_two
    have hcov : roots d (2^n) ⊆ Finset.univ.filter (fun z => R z ∈ T) := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have he := dyadic_square_eq_or_eq_neg n x.val y.val
        (unit_of_root hn hpd hx) (unit_of_root hn hpd hy) (square_diff hx hy)
      have hcast (z : ZMod (2^n)) : R z = (z.val : ZMod m) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        exact map_natCast R z.val
      simp only [T,Finset.mem_insert,Finset.mem_singleton]
      rcases he with he | he
      · left
        rw [hcast,hcast]
        exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub (x.val:ℤ) (y.val:ℤ) m).mpr
          (by exact_mod_cast he)).symm
      · right
        rw [hcast,hcast]
        apply eq_neg_of_add_eq_zero_left
        have hh : (((y.val:ℤ)+(x.val:ℤ) : ℤ) : ZMod m) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast he)
        exact_mod_cast hh
    have hquot : 2^n / m = 2 := by
      have h : 2^n = m*2 := by
        dsimp [m]
        rw [← pow_succ,Nat.sub_add_cancel hn]
      rw [h, Nat.mul_div_cancel_left _ (NeZero.pos m)]
    exact (Finset.card_le_card hcov).trans ((card_lifts_le hm T).trans (by rw [hquot]; omega))
  · rw [ite_eq_right hp2]
    refine (Finset.card_le_card (t := {x,-x}) ?_).trans Finset.card_le_two
    intro y hy
    have he := unit_square_eq_or_eq_neg hp hp2 x.val y.val
      (unit_of_root hn hpd hx) (square_diff hx hy)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases he with he | he
    · left
      rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y]
      exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub (x.val:ℤ) (y.val:ℤ) (p^n)).mpr
        (by exact_mod_cast he)).symm
    · right
      rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y]
      apply eq_neg_of_add_eq_zero_left
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((y.val:ℤ)+(x.val:ℤ)) (p^n)).mpr
        (by exact_mod_cast he)

theorem roots_mul_le (d : ℤ) {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (hcop : m.Coprime n) : (roots d (m*n)).card ≤ (roots d m).card * (roots d n).card := by
  rw [← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  apply Finset.card_le_card_of_injOn e
  · intro z hz
    have h := Finset.mem_filter.mp hz |>.2
    have he := congrArg e h
    rw [map_pow,map_intCast] at he
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd he⟩⟩
  · exact e.injective.injOn

theorem roots_bound {d : ℤ} (hd : Squarefree d) (m : ℕ) [NeZero m] :
    (roots d m).card ≤ (if 2 ∣ m then 2 else 1) * 2^m.primeFactors.card := by
  revert ‹NeZero m›
  refine Nat.recOnPrimePow (motive := fun m => ∀ [NeZero m],
    (roots d m).card ≤ (if 2 ∣ m then 2 else 1) * 2^m.primeFactors.card) ?_ ?_ ?_ m
  · intro h
    exact (h.out rfl).elim
  · intro h
    have hs : (roots d 1).card ≤ 1 := by
      simpa using Finset.card_le_univ (roots d 1)
    simpa using hs
  · intro a p n hp hpa hn ih hne
    have ha : a ≠ 0 := fun h => hne.out (by simp [h])
    let : NeZero a := ⟨ha⟩
    let : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcop := ((hp.coprime_iff_not_dvd.mpr hpa).pow_left n)
    have hf : (p^n*a).primeFactors.card = a.primeFactors.card + 1 := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ha,Nat.primeFactors_prime_pow hn.ne' hp,
        Finset.singleton_union,Finset.card_insert_of_notMem]
      exact fun he => hpa (Nat.mem_primeFactors.mp he).2.1
    refine (roots_mul_le d hcop).trans ((Nat.mul_le_mul (roots_prime_pow hp hn hd) ih).trans ?_)
    rw [hf,pow_succ']
    by_cases hp2 : p = 2
    · subst p
      have he : (2:ℕ) ∣ 2^n*a := (dvd_pow_self _ hn.ne').trans (dvd_mul_right _ _)
      simp [he,hpa,← mul_assoc]
    · have hn2 : ¬ (2:ℕ) ∣ p^n := fun he => hp2
        (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow he)).resolve_left (by decide)).symm
      simp [hp2, Nat.prime_two.dvd_mul, hn2, mul_left_comm,mul_comm]

end Conductor.NormFiber
