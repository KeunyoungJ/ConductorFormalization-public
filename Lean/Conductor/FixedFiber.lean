module

public import Conductor.BoxArea
public import Conductor.LocalEuler
public import Conductor.ResidueCRT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public noncomputable section

namespace Conductor

open Filter Set PrimitiveModel
open scoped Topology

/-- The unsieved integer pairs in the fixed discriminant and height window. -/
def integerBox (c X : ℝ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ X^(9/8:ℝ) ∧ 0 < (E.F.natAbs : ℝ) ∧ (E.F.natAbs : ℝ) < c*X}

theorem finite_integerBox (c X : ℝ) : (integerBox c X).Finite := by
  exact (finite_residueBox _ _ (Finset.univ : Finset (ZMod 1 × ZMod 1))).subset
    fun E h => ⟨h.1,h.2.1,h.2.2,Finset.mem_univ _⟩

def squareTail (c X : ℝ) (P : ℕ) : Set ShortModel :=
  {E ∈ integerBox c X | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ)^2 ∣ E.F}

/-- The missing-prime estimate for integral pairs, with the cutoff chosen
before X tends to infinity. -/
def SquareTailEstimate : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
    ∀ᶠ X in atTop, ((squareTail c X P).ncard : ℝ) / mainScale X ≤ ε

def finiteSieve (h : ArithmeticInputs) (P : Finset Nat.Primes) (X : ℝ) (q : ℕ) : Set ShortModel :=
  {E ∈ integerBox ((q:ℝ)/16) X | ∀ p ∈ P,
    letI : Fact p.val.Prime := ⟨p.property⟩
    Local.ofModel p.val E ∈ Local.stratum p.val (h p.val) (q.factorization p.val)}

theorem finite_finiteSieve (h : ArithmeticInputs) (P : Finset Nat.Primes) (X : ℝ) (q : ℕ) :
    (finiteSieve h P X q).Finite := (finite_integerBox ..).subset fun _ hx => hx.1

theorem tendsto_finiteSieve_normalized (h : ArithmeticInputs)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], Local.StabilityInput p)
    (P : Finset Nat.Primes) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun X => ((finiteSieve h P X q).ncard : ℝ) / mainScale X) atTop
      (𝓝 ((∏ p ∈ P, localDensity h p (q.factorization p.val)) *
        (realVolume * mainScale ((q:ℝ)/16)))) := by
  obtain ⟨M,S,hM,hS,hcard⟩ := finite_strata_residues h hs P q
  let c : ℝ := (q:ℝ)/16
  have hc : 0 < c := by unfold c; positivity
  have he (X : ℝ) : residueBox (X^(9/8:ℝ)) (c*X) S = finiteSieve h P X q := by
    ext E
    exact ⟨fun hx => ⟨⟨hx.1,hx.2.1,hx.2.2.1⟩,(hS E).mp hx.2.2.2⟩,
      fun hx => ⟨hx.1.1,hx.1.2.1,hx.1.2.2,(hS E).mpr hx.2⟩⟩
  rw [← hcard]
  exact (tendsto_residueBox_normalized hc hM S).congr' (Eventually.of_forall
    fun X => congrArg (fun s : Set ShortModel => (s.ncard : ℝ)/mainScale X) (he X))

private theorem image_fiber_subset (h : ArithmeticInputs) (P : Finset Nat.Primes)
    (X : ℝ) {q : ℕ} (hq : 0 < q) :
    Subtype.val '' fiber (conductor h ∘ classOf) X q ⊆ finiteSieve h P X q := by
  rintro _ ⟨E,hE,rfl⟩
  have hcut := (conductor_lt_iff (conductor h ∘ classOf) E X (conductor_dvd h E)).mp hE.1.1
  rw [hE.2] at hcut
  have he : (q:ℝ)*X/16 = (q:ℝ)/16*X := by ring
  rw [he] at hcut
  refine ⟨⟨hE.1.2,hcut.1,hcut.2⟩, ?_⟩
  intro p _
  let : Fact p.val.Prime := ⟨p.property⟩
  exact (Local.ratio_eq_iff_strata h E hq).mp hE.2 p.val

/-- A pair admitted by finitely many local conditions lies in the exact
fibre unless an omitted prime has its square dividing F. -/
theorem finiteSieve_diff_subset_squareTail (h : ArithmeticInputs) {P : Finset Nat.Primes}
    {X : ℝ} {q B : ℕ} (hq : 0 < q) (hB : max 3 q ≤ B)
    (hP : ∀ p : Nat.Primes, p.val ≤ B → p ∈ P) :
    finiteSieve h P X q \ (Subtype.val '' fiber (conductor h ∘ classOf) X q) ⊆
      squareTail ((q:ℝ)/16) X B := by
  intro E hE
  refine ⟨hE.1.1,?_⟩
  by_contra hgood
  have hnodvd (p : ℕ) (hp : p.Prime) (hBp : B < p) : ¬ (p : ℤ)^2 ∣ E.F :=
    fun hd => hgood ⟨p,hp,hBp,hd⟩
  have hprim : E.IsPrimitive := by
    intro p hp hab
    by_cases hBp : p ≤ B
    · let : Fact p.Prime := ⟨hp⟩
      have hp' := (hE.1.2 ⟨p,hp⟩ (hP ⟨p,hp⟩ hBp)).1
      exact hp' (by simpa only [Local.ofModel,PadicInt.pow_p_dvd_int_iff] using hab)
    · exact hnodvd p hp (lt_of_not_ge hBp) (sq_dvd_F_of_not_primitiveAt E hab.1 hab.2)
  have hF : E.IsNonsingular := by
    intro he
    have hp := hE.1.1.2.1
    rw [he,Int.natAbs_zero,Nat.cast_zero] at hp
    exact (lt_irrefl _) hp
  let C : PrimitiveModel := ⟨E,hprim,hF⟩
  have hr : discriminantRatio (conductor h ∘ classOf) C = q := by
    apply (Local.ratio_eq_iff_strata h C hq).mpr
    intro p hp
    by_cases hBp : p ≤ B
    · exact hE.1.2 ⟨p,hp.out⟩ (hP ⟨p,hp.out⟩ hBp)
    · have hlt := lt_of_not_ge hBp
      have h5 : 5 ≤ p := by
        have h3 : 3 < p := lt_of_le_of_lt ((le_max_left 3 q).trans hB) hlt
        have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp.out)
        omega
      have hq0 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun he => hBp ((Nat.le_of_dvd hq he).trans ((le_max_right 3 q).trans hB)))
      rw [Local.ofModel_mem_stratum_iff,hq0]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hnodvd p hp.out hlt
        (sq_dvd_F_of_dvd_ratio (conductor h ∘ classOf) C hp.out h5 (conductor_dvd h C)
          hd (prime_dvd_conductor h C hp.out h5))
  apply hE.2
  refine ⟨C,⟨?_,hr⟩,rfl⟩
  refine ⟨(conductor_lt_iff (conductor h ∘ classOf) C X (conductor_dvd h C)).mpr ?_,hE.1.1.1⟩
  rw [hr, show (q : ℝ)*X/16 = (q:ℝ)/16*X by ring]
  exact ⟨hE.1.1.2.1,hE.1.1.2.2⟩

theorem fixed_of_squareTail (h : ArithmeticInputs)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], Local.StabilityInput p)
    (ht : SquareTailEstimate) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun X => ((fiber (conductor h ∘ classOf) X q).ncard : ℝ)/mainScale X) atTop
      (𝓝 (realVolume * mainScale ((q:ℝ)/16) * fixedDensity (localDensity h) q)) := by
  classical
  let c : ℝ := (q:ℝ)/16
  let v := realVolume * mainScale c
  have hc : 0 < c := by unfold c; positivity
  let mass (P : Finset Nat.Primes) := (∏ p ∈ P, localDensity h p (q.factorization p.val)) * v
  have hmass : Tendsto mass atTop (𝓝 (v * fixedDensity (localDensity h) q)) := by
    have hprod := (multipliable_localDensity_factorization h hs q).hasProd
    have hlim : Tendsto mass atTop (𝓝 (fixedDensity (localDensity h) q * v)) := hprod.mul_const v
    simpa only [mul_comm (fixedDensity (localDensity h) q) v] using hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨B,hTail⟩ := ht c hc (ε/3) hthird
  let B' := max B (max 3 q)
  have hdist := Metric.tendsto_nhds.mp hmass (ε/3) hthird
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp hdist
  let P := P₀ ∪ (Finset.range (B'+1)).subtype Nat.Prime
  have hP (p : Nat.Primes) (hp : p.val ≤ B') : p ∈ P :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))))
  have hm := hP₀ P Finset.subset_union_left
  have hTr := Metric.tendsto_nhds.mp (tendsto_finiteSieve_normalized h hs P hq) (ε/3) hthird
  filter_upwards [eventually_gt_atTop (0:ℝ),hTail,hTr] with X hX htail htend
  let F := fiber (conductor h ∘ classOf) X q
  let I : Set ShortModel := Subtype.val '' F
  let J := finiteSieve h P X q
  have hI : I.ncard = F.ncard := ncard_image_of_injective F Subtype.val_injective
  have hIJ : I ⊆ J := image_fiber_subset h P X hq
  have hcnt := ncard_sdiff_add_ncard_of_subset hIJ (finite_finiteSieve h P X q)
  have hmain : 0 < mainScale X := Real.rpow_pos_of_pos hX _
  have hdiff : dist ((F.ncard : ℝ)/ mainScale X) (J.ncard / mainScale X) ≤ ε/3 := by
    have hs : J \ I ⊆ squareTail c X B :=
      (finiteSieve_diff_subset_squareTail h hq (le_max_right ..) hP).trans
        (fun _ hx => ⟨hx.1,hx.2.imp fun p hp => ⟨hp.1,(le_max_left B _).trans_lt hp.2.1,hp.2.2⟩⟩)
    have hd := (Nat.cast_le (α := ℝ)).mpr
      (ncard_le_ncard hs ((finite_integerBox c X).subset fun _ hx => hx.1))
    have he : (((J \ I).ncard : ℝ) + F.ncard) = J.ncard := by
      exact_mod_cast (hI ▸ hcnt)
    rw [Real.dist_eq,← he,add_div, add_comm (((J \ I).ncard : ℝ) / mainScale X),
      sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right hd hmain.le).trans htail
  have htend' : dist (J.ncard / mainScale X) (mass P) < ε/3 := htend
  calc
    _ ≤ dist (F.ncard / mainScale X) (J.ncard / mainScale X) +
      (dist (J.ncard / mainScale X) (mass P) + dist (mass P) (v * fixedDensity (localDensity h) q)) :=
        (dist_triangle ..).trans (add_le_add le_rfl (dist_triangle _ (mass P) _))
    _ < _ := by linarith

end Conductor
