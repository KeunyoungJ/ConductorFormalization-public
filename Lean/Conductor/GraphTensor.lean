module

public import Conductor.ProjectiveFrame
import Mathlib.Tactic.Ring

/-! Segre relations and coordinate recovery at arbitrary points of the graph. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

inductive DirectionFactor
  | zero | pole | one | diagonal
  deriving DecidableEq

instance : Fintype DirectionFactor where
  elems := {.zero,.pole,.one,.diagonal}
  complete i := by cases i <;> simp

abbrev Factor (n : ℕ) := Fin n ⊕ DirectionFactor

abbrev Coord (n : ℕ) : Factor n → Type
  | .inl _ => Bool
  | .inr .zero | .inr .pole | .inr .one => LineIndex n
  | .inr .diagonal => MinorIndex n

variable {n : ℕ} {R : Type} [CommRing R]

abbrev FactorIndex (n : ℕ) := (i : Factor n) → Coord n i

def pack (k : Index n) : FactorIndex n
  | .inl i => k.1 i
  | .inr .zero => k.2.1
  | .inr .pole => k.2.2.1
  | .inr .one => k.2.2.2.1
  | .inr .diagonal => k.2.2.2.2

def unpack (k : FactorIndex n) : Index n :=
  (fun i => k (.inl i), k (.inr .zero), k (.inr .pole), k (.inr .one), k (.inr .diagonal))

@[simp] theorem unpack_pack (k : Index n) : unpack (pack k) = k := rfl

@[simp] theorem pack_unpack (k : FactorIndex n) : pack (unpack k) = k := by
  funext i
  rcases i with i | (_ | _ | _ | _) <;> rfl

def factorValue (a b : Fin n → R) (v : Directions n R) :
    (i : Factor n) → Coord n i → R
  | .inl i => fun c => if c then a i else b i
  | .inr .zero => v.zero
  | .inr .pole => v.pole
  | .inr .one => v.one
  | .inr .diagonal => v.diagonal

theorem segre_factor (a b : Fin n → R) (v : Directions n R) (k : FactorIndex n) :
    segre a b v (unpack k) = ∏ i, factorValue a b v i (k i) := by
  rw [Fintype.prod_sum_type]
  have hu : (univ : Finset DirectionFactor) = {.zero,.pole,.one,.diagonal} := rfl
  simp [hu, segre, unpack, Directions.tensor, factorValue, mul_assoc]
  rfl

def substitute (k : Index n) (i : Factor n) (c : Coord n i) : Index n :=
  unpack (Function.update (pack k) i c)

@[simp] theorem substitute_self (k : Index n) (i : Factor n) :
    substitute k i (pack k i) = k := by simp [substitute,Function.update_eq_self]

theorem segre_swap (a b : Fin n → R) (v : Directions n R) (k l : Index n) (i : Factor n) :
    segre a b v (substitute l i (pack k i)) *
      segre a b v (substitute k i (pack l i)) = segre a b v l * segre a b v k := by
  let f := factorValue a b v
  have he (m : Index n) : segre a b v m = ∏ j, f j (pack m j) := by
    simpa only [unpack_pack] using segre_factor a b v (pack m)
  simp only [he, substitute, pack_unpack]
  have hs (p p' : FactorIndex n) :
      (∏ j, f j (Function.update p i (p' i) j)) =
        f i (p' i) * ∏ j ∈ univ.erase i, f j (p j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hs,hs,← mul_prod_erase _ (fun j => f j (pack l j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => f j (pack k j)) (mem_univ i)]
  ring

theorem tensor_eq_product {A : Type} [Fintype A] [DecidableEq A] {B : A → Type}
    (z : (∀ a, B a) → R) (k : ∀ a, B a) (hk : z k = 1)
    (h : ∀ l i, z (Function.update l i (k i)) * z (Function.update k i (l i)) = z l)
    (l : ∀ a, B a) :
    z l = ∏ i, z (Function.update k i (l i)) := by
  classical
  let f (s : Finset A) (i : A) : B i := if i ∈ s then l i else k i
  have hf (s : Finset A) : z (f s) = ∏ i ∈ s, z (Function.update k i (l i)) := by
    induction s using Finset.induction_on with
    | empty => simpa [f] using hk
    | @insert i s hi ih =>
      have he : Function.update (f (insert i s)) i (k i) = f s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f,hi]
        · simp [f,Finset.mem_insert,hj]
      simpa only [he, f, Finset.mem_insert_self, ↓reduceIte, Finset.prod_insert hi, ih, mul_comm]
        using (h (f (insert i s)) i).symm
  simpa [f] using hf univ

attribute [local instance] MvPolynomial.gradedAlgebra

def factorAt (q : Model n) (k : Index n) (i : Factor n) (c : Coord n i) : pointField q.val :=
  coordinatesAt q.val k (substitute k i c)

theorem factorAt_pivot (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (i : Factor n) : factorAt q k i (pack k i) = 1 := by
  rw [factorAt,substitute_self,coordinatesAt_pivot q.val hk]

theorem coordinatesAt_swap (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (l : Index n) (i : Factor n) :
    coordinatesAt q.val k (substitute l i (pack k i)) * factorAt q k i (pack l i) =
      coordinatesAt q.val k l := by
  let f : MvPolynomial (Index n) ℚ :=
    X (substitute l i (pack k i)) * X (substitute k i (pack l i)) - X l
  have h := coordinatesAt_identity (parametrization n) q hk f (fun x hx => by
    simp only [f,map_sub,map_mul,eval_X,Pi.smul_apply,smul_eq_mul]
    have hs := segre_swap x (fun _ => (1 : ℚ)) (directions x) k l i
    have hv : value (parametrization n) x k = affine x k := congrFun (value_eq x) k
    rw [hv] at hx
    simp only [value_eq]
    change (_ * affine x _)*(_ * affine x _) - _ * affine x l = 0
    rw [show (affine x k)⁻¹ * affine x (substitute l i (pack k i)) *
      ((affine x k)⁻¹ * affine x (substitute k i (pack l i))) =
      (affine x k)⁻¹ * (affine x k)⁻¹ *
        (affine x (substitute l i (pack k i)) * affine x (substitute k i (pack l i))) by ring]
    change affine x _ * affine x _ = affine x l * affine x k at hs
    rw [hs]
    field_simp
    ring)
  simpa only [f,map_sub,map_mul,aeval_X,sub_eq_zero,factorAt] using h

/-- Every point of the projective graph has the expected Segre factors,
including over its boundary and its exceptional fibers. -/
theorem coordinatesAt_factor (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (l : Index n) :
    coordinatesAt q.val k l = ∏ i, factorAt q k i (pack l i) := by
  let z (idx : FactorIndex n) := coordinatesAt q.val k (unpack idx)
  have hz : z (pack k) = 1 := by simp only [z,unpack_pack,coordinatesAt_pivot q.val hk]
  have h (l' : FactorIndex n) (i : Factor n) := coordinatesAt_swap q hk (unpack l') i
  have hs : ∀ l' i, z (Function.update l' i (pack k i)) *
      z (Function.update (pack k) i (l' i)) = z l' := fun l' i => by
    simpa only [z,factorAt,substitute,pack_unpack] using h l' i
  simpa only [z,factorAt,substitute,unpack_pack] using tensor_eq_product z (pack k) hz hs (pack l)

theorem coordinatesAt_substitute_mul (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal) (l : Index n) (i : Factor n) (c : Coord n i) :
    coordinatesAt q.val k (substitute l i c) * factorAt q k i (pack l i) =
      coordinatesAt q.val k l * factorAt q k i c := by
  rw [coordinatesAt_factor q hk,coordinatesAt_factor q hk,substitute,pack_unpack]
  let v := factorAt q k
  rw [← mul_prod_erase _ (fun j => v j (Function.update (pack l) i c j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => v j (pack l j)) (mem_univ i),Function.update_self]
  have he : (∏ j ∈ univ.erase i, v j (Function.update (pack l) i c j)) =
      ∏ j ∈ univ.erase i, v j (pack l j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

abbrev Slice (n : ℕ) := Σ i : Factor n, Coord n i

def genericFactor (x : Fin n → ℚ) (k : Index n) (s : Slice n) : ℚ :=
  (factorValue x (fun _ => 1) (directions x) s.1 (pack k s.1))⁻¹ *
    factorValue x (fun _ => 1) (directions x) s.1 s.2

private theorem segre_substitute {K : Type} [Field K] (a b : Fin n → K)
    (v : Directions n K) (k : Index n) (hk : segre a b v k ≠ 0)
    (i : Factor n) (c : Coord n i) :
    (segre a b v k)⁻¹ * segre a b v (substitute k i c) =
      (factorValue a b v i (pack k i))⁻¹ * factorValue a b v i c := by
  let f := factorValue a b v
  have h (c' : Coord n i) : segre a b v (substitute k i c') =
      f i c' * ∏ j ∈ univ.erase i, f j (pack k j) := by
    rw [substitute, segre_factor, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hp := h (pack k i)
  rw [substitute_self] at hp
  rw [hp] at hk
  rw [h, hp, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (right_ne_zero_of_mul hk), mul_one]

/-- A polynomial relation among the normalized Segre factors can be checked
on the affine parametrization. -/
theorem factorAt_identity (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (f : MvPolynomial (Slice n) ℚ)
    (h : ∀ x : Fin n → ℚ, affine x k ≠ 0 →
      eval (genericFactor x k) f = 0) :
    aeval (fun s : Slice n => factorAt q k s.1 s.2) f = 0 := by
  let σ (s : Slice n) : Index n := substitute k s.1 s.2
  have he := coordinatesAt_identity (parametrization n) q hk (rename σ f) (fun x hx => by
    rw [value_eq] at hx ⊢
    rw [eval_rename]
    have hf : ((affine x k)⁻¹ • affine x) ∘ σ = genericFactor x k := by
      funext s
      exact segre_substitute x (fun _ => 1) (directions x) k hx s.1 s.2
    rw [hf]
    exact h x hx)
  rwa [aeval_rename] at he

end Conductor.Diagonal.Graph
