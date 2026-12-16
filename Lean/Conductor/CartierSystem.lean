module

public import Conductor.CartierAtlas
public import Conductor.GraphPointHeight

/-! A finite base-point-free linear system gives a Cartier presentation.
Its ratios are regular units on actual intersections. The corresponding
projective logarithmic height on scheme-valued points is independent of
the chosen trivialization. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.CartierAtlas

open AlgebraicGeometry CategoryTheory Graph

variable {W : Scheme.{0}} {K : Type} [Field K] {I : Type} {n : ℕ}
  (A : CartierAtlas W K I n) {T : Scheme.{0}}

/-- A point with a chosen affine chart above it. -/
structure Lift (P : rationalBase ⟶ W) where
  index : I
  eval : A.RingAt index →+* ℚ
  over : Spec.map (CommRingCat.ofHom eval) ≫ A.incl index = P

theorem lift_exists (P : rationalBase ⟶ W) : Nonempty (A.Lift P) := by
  obtain ⟨i,hi⟩ := A.cover (P rationalOrigin)
  have : IsOpenImmersion (A.incl i) := A.immersion i
  have he : Set.range P ⊆ Set.range (A.incl i) := by
    rintro _ ⟨q,rfl⟩
    rwa [Subsingleton.elim q rationalOrigin]
  let f := IsOpenImmersion.lift (A.incl i) P he
  refine ⟨i,(Spec.preimage f).hom,?_⟩
  change Spec.map (Spec.preimage f) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

def liftPoint (P : rationalBase ⟶ W) : A.Lift P := Classical.choice (A.lift_exists P)

/-- In chart i the section indexed by pivot i trivializes the bundle.
The entries are the regular coefficients of all sections in that frame. -/
structure System (C : Type) where
  sectionValue : C → K
  pivot : I → C
  ne : ∀ i, sectionValue (pivot i) ≠ 0
  entry : ∀ i, C → A.RingAt i
  ratio : ∀ i c, A.ρ i (entry i c) = sectionValue c / sectionValue (pivot i)

namespace System

variable {A} {C : Type} (L : A.System C) {i j k : I}

@[simp] theorem entry_pivot (i : I) : L.entry i (L.pivot i) = 1 := by
  apply A.injective i
  rw [L.ratio,div_self (L.ne i),map_one]

theorem compatible (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (h : u ≫ A.incl i = v ≫ A.incl j) (c : C) :
    A.read u (L.entry i (L.pivot j)) * A.read v (L.entry j c) = A.read u (L.entry i c) := by
  apply A.overlap_identity u v h
  rw [L.ratio,L.ratio,L.ratio,mul_comm,div_mul_div_cancel₀ (L.ne j)]

/-- Transition unit on any scheme mapping to the overlap. -/
def changeFrame (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (h : u ≫ A.incl i = v ≫ A.incl j) : Γ(T, ⊤)ˣ where
  val := A.read u (L.entry i (L.pivot j))
  inv := A.read v (L.entry j (L.pivot i))
  val_inv := by rw [L.compatible u v h,L.entry_pivot,map_one]
  inv_val := by rw [L.compatible v u h.symm,L.entry_pivot,map_one]

theorem changeFrame_cocycle (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (w : T ⟶ A.Patch k) (h : u ≫ A.incl i = v ≫ A.incl j)
    (h' : v ≫ A.incl j = w ≫ A.incl k) :
    L.changeFrame u v h * L.changeFrame v w h' = L.changeFrame u w (h.trans h') :=
  Units.ext (L.compatible u v h (L.pivot k))

theorem changeFrame_pull {S : Scheme.{0}} (f : S ⟶ T)
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    Units.map f.appTop.hom.toMonoidHom (L.changeFrame u v h) =
      L.changeFrame (f ≫ u) (f ≫ v) (by rw [Category.assoc,Category.assoc,h]) :=
  Units.ext (A.read_comp f u _)

variable {P : rationalBase ⟶ W}

def vector (p : A.Lift P) (c : C) : ℚ := p.eval (L.entry p.index c)

@[simp] theorem vector_pivot (p : A.Lift P) : L.vector p (L.pivot p.index) = 1 := by
  rw [vector,entry_pivot,map_one]

theorem vector_ne (p : A.Lift P) : L.vector p ≠ 0 := by
  intro h
  have := L.vector_pivot p
  rw [h,Pi.zero_apply] at this
  exact zero_ne_one this

theorem vector_change (p q : A.Lift P) :
    L.vector p (L.pivot q.index) • L.vector q = L.vector p := by
  funext c
  have h := L.compatible _ _ (p.over.trans q.over.symm) c
  rw [A.read_Spec,A.read_Spec,A.read_Spec,← map_mul] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).1 h

def point (P : rationalBase ⟶ W) : Projectivization ℚ (C → ℚ) :=
  Projectivization.mk ℚ _ (L.vector_ne (A.liftPoint P))

theorem point_eq (p : A.Lift P) :
    L.point P = Projectivization.mk ℚ _ (L.vector_ne p) :=
  (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨_,L.vector_change (A.liftPoint P) p⟩

theorem height_eq [Finite C] (p : A.Lift P) :
    (L.point P).logHeight = Height.logHeight (L.vector p) := by
  rw [L.point_eq p,Projectivization.logHeight_mk]

end System

end Conductor.Diagonal.CartierAtlas
