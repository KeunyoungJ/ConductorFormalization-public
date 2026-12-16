module

public import Conductor.GraphFrames
public import Conductor.GraphAffineChart
import Mathlib.Tactic.Ring

/-! The common-pivot opens cover the full finite diagonal fiber, including
the points over the two finite marked centers. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def supportOf (d : DirectionFactor) : Coord n (.inr d) → Finset (Fin n) :=
  match d with
  | .zero | .pole | .one => fun c => {c.1}
  | .diagonal => fun c => {c.1.1,c.1.2}

def withoutPadding (d : DirectionFactor) : Coord n (.inr d) → Coord n (.inr d) :=
  match d with
  | .zero | .pole | .one => fun c => (c.1,Pivot.blank n)
  | .diagonal => fun c => (c.1,Pivot.blank n)

def choiceOf (d : DirectionFactor) : Coord n (.inr d) → Choice n :=
  match d with
  | .zero | .pole | .one => Prod.snd
  | .diagonal => Prod.snd

private theorem generic_numerator (x : Fin n → ℚ) {k : Index n} (hk : k.1 = Pivot.blank n)
    (i : Fin n) : genericFactor x k (numeratorSlice i) = x i := by
  simp [genericFactor,numeratorSlice,pack,factorValue,hk,Pivot.blank]

private theorem generic_padding (x : Fin n → ℚ) (k : Index n) (d : DirectionFactor)
    (c : Coord n (.inr d)) :
    genericFactor x k ⟨.inr d,c⟩ =
      genericFactor x k ⟨.inr d,withoutPadding d c⟩ *
        padding x (fun _ => 1) (supportOf d c) (choiceOf d c) := by
  cases d <;> simp only [genericFactor,withoutPadding,supportOf,choiceOf,directions,factorValue,
    lines,minors,sections,padding,Pivot.blank,Bool.false_eq_true,↓reduceIte,prod_const_one,mul_one,one_mul,
    mul_assoc] <;> rfl

private theorem finite_padding (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hb : k.1 = Pivot.blank n) (d : DirectionFactor) (c : Coord n (.inr d)) :
    factorAt q k (.inr d) c = factorAt q k (.inr d) (withoutPadding d c) *
      padding (slicesAt q k ∘ numeratorSlice) (fun _ => 1) (supportOf d c) (choiceOf d c) := by
  let f : MvPolynomial (Slice n) ℚ := X ⟨.inr d,c⟩ -
    X ⟨.inr d,withoutPadding d c⟩ *
      padding (X ∘ numeratorSlice) (fun _ => 1) (supportOf d c) (choiceOf d c)
  have h := factorAt_identity q hk f (fun x _ => by
    simp only [f,map_sub,map_mul,map_prod,eval_X,padding,apply_ite (eval (genericFactor x k)),Function.comp_apply,
      generic_numerator x hb,map_one,sub_eq_zero]
    exact generic_padding x k d c)
  change aeval (slicesAt q k) f = 0 at h
  simpa only [f,map_sub,map_mul,map_prod,aeval_X,padding,apply_ite (aeval (slicesAt q k)),
    Function.comp_apply,map_one,sub_eq_zero,slicesAt] using h

theorem exists_finite_pivot (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (h : ∀ i : Fin n, factorAt q k (.inl i) false ≠ 0) :
    ∃ l : Index n, l.1 = Pivot.blank n ∧ X l ∉ q.val.asHomogeneousIdeal := by
  let l : Index n := (Pivot.blank n,k.2)
  refine ⟨l,rfl,?_⟩
  rw [← coordinatesAt_ne_zero q.val hk,coordinatesAt_factor q hk,prod_ne_zero_iff]
  rintro (i | d) _
  · exact h i
  · rw [show pack l (.inr d) = pack k (.inr d) by cases d <;> rfl, factorAt_pivot q hk]
    exact one_ne_zero

def minorSlice (i j : Fin n) : Slice n :=
  ⟨.inr .diagonal, ((i,j),Pivot.blank n)⟩

private theorem minorAt_cocycle (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (i j l : Fin n) :
    slicesAt q k (minorSlice i j) + slicesAt q k (minorSlice j l) =
      slicesAt q k (minorSlice i l) := by
  let f : MvPolynomial (Slice n) ℚ := X (minorSlice i j) + X (minorSlice j l) - X (minorSlice i l)
  have h := factorAt_identity q hk f (fun x _ => by
    simp only [f,map_sub,map_add,eval_X,sub_eq_zero]
    simp [genericFactor,minorSlice,factorValue,directions,minors,sections,Pivot.blank]
    ring)
  simpa only [f,map_add,map_sub,aeval_X,sub_eq_zero,slicesAt] using h

private theorem exists_minor_at (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hb : k.1 = Pivot.blank n) (i : Fin n) :
    ∃ j : Fin n, i ≠ j ∧ slicesAt q k (minorSlice j i) ≠ 0 := by
  rcases hcoord : k.2.2.2.2 with ⟨⟨a,b⟩,c⟩
  have hp : factorAt q k (.inr .diagonal) ((a,b),c) = 1 := by
    rw [← hcoord]
    exact factorAt_pivot q hk (.inr .diagonal)
  rw [finite_padding q hk hb] at hp
  have hab : slicesAt q k (minorSlice a b) ≠ 0 :=
    left_ne_zero_of_mul (hp.symm ▸ one_ne_zero)
  have hzero : slicesAt q k (minorSlice i i) = 0 := by
    let m := slicesAt q k (minorSlice i i)
    have h : m + m = m + 0 := (minorAt_cocycle q hk i i i).trans (add_zero m).symm
    exact add_left_cancel h
  by_contra! he
  have he' (j : Fin n) : slicesAt q k (minorSlice j i) = 0 := by
    by_cases h : i = j
    · simpa only [← h] using hzero
    · exact he j h
  exact hab (by simpa only [he',add_zero] using minorAt_cocycle q hk a b i)

/-- Suppose the base pivot uses all denominators and the normalized
numerators coincide. Then the point is in a common-pivot chart. -/
theorem exists_common_pivot_of_finite_diagonal [NeZero n]
    (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hb : k.1 = Pivot.blank n) (z : pointField q.val)
    (hz : ∀ i : Fin n, slicesAt q k (numeratorSlice i) = z) :
    ∃ p : Pivot n, q ∈ p.openChart := by
  have hden (i : Fin n) : slicesAt q k (denominatorSlice i) = 1 := by
    simpa only [slicesAt,denominatorSlice,pack,hb,Pivot.blank] using factorAt_pivot q hk (.inl i)
  let lineBlank (a : Fin n) (d : DirectionFactor) : Coord n (.inr d) :=
    match d with
    | .zero | .pole | .one => (a,Pivot.blank n)
    | .diagonal => ((a,a),Pivot.blank n)
  have hraw (d : DirectionFactor) (a : Fin n) (h : match d with
      | .zero => z ≠ 0 | .pole => True | .one => z ≠ 1 | .diagonal => False) :
      factorAt q k (.inr d) (lineBlank a d) ≠ 0 := by
    apply left_ne_zero_of_mul
    rw [directionsAt_proportional q hk]
    cases d <;> simp [selectDirection,factorValue,rawAt,rawDirections,padding,lineBlank,
      Pivot.blank,Function.comp_apply,hz,hden,sub_ne_zero] at h ⊢ <;> exact h
  have hex (d : DirectionFactor) :
      ∃ c : Coord n (.inr d), factorAt q k (.inr d) (withoutPadding d c) ≠ 0 := by
    let c := pack k (.inr d)
    have h := factorAt_pivot q hk (.inr d)
    rw [finite_padding q hk hb] at h
    exact ⟨c,left_ne_zero_of_mul (h.symm ▸ one_ne_zero)⟩
  let blank := Pivot.blank n
  have hs : ∃ i : Fin n, factorAt q k (.inr .zero) (i,blank) ≠ 0 ∧
      factorAt q k (.inr .one) (i,blank) ≠ 0 := by
    by_cases h₀ : z = 0
    · obtain ⟨c,hc⟩ := hex .zero
      have h₁ : z ≠ 1 := by simp [h₀]
      exact ⟨c.1,hc,hraw .one c.1 h₁⟩
    · obtain ⟨c,hc⟩ := hex .one
      exact ⟨c.1,hraw .zero c.1 h₀,hc⟩
  obtain ⟨i,hi₀,hi₁⟩ := hs
  obtain ⟨j,hij,hj⟩ := exists_minor_at q hk hb i
  let p : Pivot n := ⟨i,j,hij⟩
  have hpole := hraw .pole i trivial
  refine ⟨p,?_⟩
  change X p.pivot ∉ q.val.asHomogeneousIdeal
  rw [← coordinatesAt_ne_zero q.val hk,coordinatesAt_factor q hk,prod_ne_zero_iff]
  rintro (a | (_ | _ | _ | _)) _
  · exact (hden a).trans_ne one_ne_zero
  · exact hi₀
  · exact hpole
  · exact hi₁
  · exact hj

/-- The finite common-pivot cover is independent of the initial choice of
normalizing Segre coordinate. -/
theorem exists_common_pivot_of_diagonal [NeZero n] (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hfinite : ∀ i : Fin n, factorAt q k (.inl i) false ≠ 0)
    (hdiag : ∀ i j : Fin n, factorAt q k (.inl i) true * factorAt q k (.inl j) false =
      factorAt q k (.inl j) true * factorAt q k (.inl i) false) :
    ∃ p : Pivot n, q ∈ p.openChart := by
  obtain ⟨l,hlbase,hl⟩ := exists_finite_pivot q hk hfinite
  let a (i : Fin n) := factorAt q k (.inl i) true
  let b (i : Fin n) := factorAt q k (.inl i) false
  have h (i : Fin n) : slicesAt q l (numeratorSlice i) = a i / b i := by
    apply (eq_div_iff (hfinite i)).mpr
    have hs := coordinatesAt_substitute_mul q hk l (.inl i) true
    rw [show pack l (.inl i) = false by simp [pack,hlbase,Pivot.blank]] at hs
    rw [← coordinatesAt_rebase q.val hl] at hs
    have hne := (coordinatesAt_ne_zero q.val hk l).mpr hl
    apply mul_right_cancel₀ hne
    change (coordinatesAt q.val l (substitute l (.inl i) true) * b i) *
      coordinatesAt q.val k l = _
    calc
      _ = coordinatesAt q.val l (substitute l (.inl i) true) *
            coordinatesAt q.val k l * b i := by ring
      _ = _ := hs.trans (mul_comm _ _)
  refine exists_common_pivot_of_finite_diagonal q hl hlbase (a 0 / b 0) fun i => ?_
  rw [h i]
  exact (div_eq_div_iff (hfinite i) (hfinite 0)).mpr (hdiag i 0)

end Conductor.Diagonal.Graph
