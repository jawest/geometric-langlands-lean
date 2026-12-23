import GLCCurveOverlapHorizontal
import Mathlib.CategoryTheory.Equivalence

/-!
# Descent of horizontal arrows over a finite principal cover

Objects have finite projective modules with ordinary Leibniz operators. A chart
arrow is required to commute with the supplied transitions on the full overlaps.
-/

open TensorProduct CategoryTheory GLCCurveConnectionGlue GLCCurvePairwise
open GLCCurvePrincipalAdapter
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 75000

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

structure Global where
  M : Type u
  [group : AddCommGroup M]
  [mod : Module A M]
  [fin : Module.Finite A M]
  [proj : Module.Projective A M]
  op : M →+ (Ω[A⁄k] ⊗[A] M)
  rule : Leibniz k A M op

attribute [instance] Global.group Global.mod Global.fin Global.proj

variable {A} {s : Set A} (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]

structure Charts where
  M : s → Type u
  [group : ∀ i, AddCommGroup (M i)]
  [base : ∀ i, Module A (M i)]
  [mod : ∀ i, Module (R i) (M i)]
  [tower : ∀ i, IsScalarTower A (R i) (M i)]
  [fin : ∀ i, Module.Finite (R i) (M i)]
  [proj : ∀ i, Module.Projective (R i) (M i)]
  T : Transitions A R M
  op : ∀ i, M i →+ (Ω[R i⁄k] ⊗[R i] M i)
  rule : ∀ i, Leibniz k (R i) (M i) (op i)
  hor : HorizontalTransitions R M T op rule

attribute [instance] Charts.group Charts.base Charts.mod Charts.tower Charts.fin Charts.proj

variable {k R}

section Laws
variable {P Q N : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  [AddCommGroup N] [Module A N] {C : P →+ (Ω[A⁄k] ⊗[A] P)}
  {D : Q →+ (Ω[A⁄k] ⊗[A] Q)} {E : N →+ (Ω[A⁄k] ⊗[A] N)}

theorem identity_horizontal : Horizontal C C LinearMap.id := by
  intro x
  simp

theorem compose_horizontal {f : P →ₗ[A] Q} {g : Q →ₗ[A] N}
    (hf : Horizontal C D f) (hg : Horizontal D E g) : Horizontal C E (g.comp f) := by
  intro x
  rw [LinearMap.comp_apply, hg, hf]
  generalize C x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a b => rfl

end Laws

structure Arrow (X Y : Global k A) where
  lin : X.M →ₗ[A] Y.M
  hor : Horizontal X.op Y.op lin

theorem arrow_ext {X Y : Global k A} {f g : Arrow X Y} (h : f.lin = g.lin) : f = g := by
  cases f; cases g; congr

instance globalCategory : Category (Global k A) where
  Hom := Arrow
  id _ := ⟨LinearMap.id, identity_horizontal⟩
  comp f g := ⟨g.lin.comp f.lin, compose_horizontal f.hor g.hor⟩
  id_comp _ := arrow_ext rfl
  comp_id _ := arrow_ext rfl
  assoc _ _ _ := arrow_ext rfl

structure Family (X Y : Charts k R) where
  lin : ∀ i, X.M i →ₗ[R i] Y.M i
  hor : ∀ i, Horizontal (X.op i) (Y.op i) (lin i)
  square : ∀ i j (x : R i ⊗[A] X.M j),
    Y.T.map i j (((lin j).restrictScalars A).lTensor (R i) x) =
      ((lin i).restrictScalars A).lTensor (R j) (X.T.map i j x)

theorem family_ext {X Y : Charts k R} {f g : Family X Y} (h : f.lin = g.lin) : f = g := by
  cases f; cases g; congr

def identity (X : Charts k R) : Family X X where
  lin _ := LinearMap.id
  hor _ := identity_horizontal
  square i j x := by
    have eq (i j : s) :
        ((LinearMap.id : X.M j →ₗ[R j] X.M j).restrictScalars A).lTensor (R i) =
          LinearMap.id := by change (LinearMap.id : X.M j →ₗ[A] X.M j).lTensor (R i) = _; simp
    rw [eq, eq]
    rfl

def compose {X Y Z : Charts k R} (f : Family X Y) (g : Family Y Z) : Family X Z where
  lin i := (g.lin i).comp (f.lin i)
  hor i := compose_horizontal (f.hor i) (g.hor i)
  square i j x := by
    have eq (i j : s) (x : R i ⊗[A] X.M j) :
        (((g.lin j).comp (f.lin j)).restrictScalars A).lTensor (R i) x =
        ((g.lin j).restrictScalars A).lTensor (R i)
          (((f.lin j).restrictScalars A).lTensor (R i) x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
      | tmul a b => rfl
    rw [eq, eq, g.square, f.square]

instance chartCategory : Category (Charts k R) where
  Hom := Family
  id := identity
  comp := compose
  id_comp _ := family_ext rfl
  comp_id _ := family_ext rfl
  assoc _ _ _ := family_ext rfl

variable [Finite s] (hs : Ideal.span s = ⊤) (X Y : Charts k R)

abbrev Fixed (X : Charts k R) :=
  ↥(GLCAmitsurCoaction.invariants A (Sections R) (Pack X.M) (datum A R X.M X.T))

include hs in
theorem finite_projective :
    Module.Finite A (Fixed X) ∧ Module.Projective A (Fixed X) := by
  letI := product_faithful R hs
  obtain ⟨hf,hp⟩ := pack_projective R X.M
  exact GLCFiniteDescent.finite_projective_invariants A (Sections R) (Pack X.M)
    (datum A R X.M X.T) hf hp

def realize (hs : Ideal.span s = ⊤) (X : Charts k R) : Global k A where
  M := Fixed X
  fin := (finite_projective hs X).1
  proj := (finite_projective hs X).2
  op := (GLCCurvePairwise.effective_horizontal R X.M X.T X.op X.rule hs X.hor).exists.choose
  rule := (GLCCurvePairwise.effective_horizontal R X.M X.T X.op X.rule hs X.hor).exists.choose_spec.1

abbrev patch (i : s) := chart R X.M X.T i

theorem realize_restrict (i : s) :
    Restricts (realize hs X).op (patch X i) (X.op i) :=
  (GLCCurvePairwise.effective_horizontal R X.M X.T X.op X.rule hs X.hor).exists.choose_spec.2 i

theorem project (i : s) (m : Fixed X) :
    patch X i (1 ⊗ₜ[A] m) = m.val i := by rw [patch, chart_tmul, one_smul]

variable {X Y}

def onTuples (f : Family X Y) : Fixed X →ₗ[A] Fixed Y where
  toFun m := ⟨fun i => f.lin i (m.val i), by
    apply (invariant_iff A R Y.M Y.T _).mpr
    intro i j
    have e := f.square i j (1 ⊗ₜ[A] m.val j)
    rw [(invariant_iff A R X.M X.T _).mp m.property i j, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul] at e
    exact e⟩
  map_add' m n := Subtype.ext <| funext fun i => map_add (f.lin i) (m.val i) (n.val i)
  map_smul' a m := Subtype.ext <| funext fun i =>
    map_smul ((f.lin i).restrictScalars A) a (m.val i)

theorem onTuples_agrees (f : Family X Y) (i : s) :
    Agrees (onTuples f) (patch X i) (patch Y i) (f.lin i) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul b m =>
    rw [patch, patch, LinearMap.baseChange_tmul, chart_tmul, chart_tmul, map_smul]
    rfl

theorem criterion (f : Fixed X →ₗ[A] Fixed Y) (g : ∀ i, X.M i →ₗ[R i] Y.M i)
    (h : ∀ i, Agrees f (patch X i) (patch Y i) (g i)) :
    Horizontal (realize hs X).op (realize hs Y).op f ↔
      ∀ i, Horizontal (X.op i) (Y.op i) (g i) :=
  horizontal_cover_iff (realize hs X).op (realize hs Y).op f R (patch X) (patch Y)
    g X.op Y.op (realize_restrict hs X) (realize_restrict hs Y) X.rule Y.rule hs h

variable (k R) in
def descend (hs : Ideal.span s = ⊤) : Charts k R ⥤ Global k A where
  obj := realize hs
  map f := ⟨onTuples f, (criterion hs (onTuples f) f.lin (onTuples_agrees f)).mpr f.hor⟩
  map_id _ := arrow_ext rfl
  map_comp _ _ := arrow_ext rfl

/-- Transition on a doubly scaled invariant section, in chart order. -/
theorem transition (X : Charts k R) (i j : s) (b : R i) (c : R j) (m : Fixed X) :
    X.T.map i j (b ⊗ₜ[A] (c • m.val j)) = c ⊗ₜ[A] (b • m.val i) := by
  have h := X.T.left i j b (1 ⊗ₜ[A] m.val j)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    (invariant_iff A R X.M X.T m.val).mp m.property i j] at h
  have e := X.T.right i j c (b ⊗ₜ[A] m.val j)
  rw [h] at e
  change _ = c • ((1 : R j) ⊗ₜ[A] (b • m.val i)) at e
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at e
  exact e

def restrictLin (f : Fixed X →ₗ[A] Fixed Y) (i : s) : X.M i →ₗ[R i] Y.M i :=
  (patch Y i).toLinearMap.comp ((f.baseChange (R i)).comp (patch X i).symm.toLinearMap)

theorem restrict_agrees (f : Fixed X →ₗ[A] Fixed Y) (i : s) :
    Agrees f (patch X i) (patch Y i) (restrictLin f i) := by
  intro t
  simp only [restrictLin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem restrict_apply (f : Fixed X →ₗ[A] Fixed Y) (i : s) (m : Fixed X) :
    restrictLin f i (m.val i) = (f m).val i := by
  rw [← project X i, restrict_agrees, LinearMap.baseChange_tmul, project]

theorem restrict_square (f : Fixed X →ₗ[A] Fixed Y) (i j : s) (x : R i ⊗[A] X.M j) :
    Y.T.map i j (((restrictLin f j).restrictScalars A).lTensor (R i) x) =
      ((restrictLin f i).restrictScalars A).lTensor (R j) (X.T.map i j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul b p =>
    obtain ⟨t,rfl⟩ := (patch X j).surjective p
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => rw [map_add, tmul_add, map_add, map_add, hc, hd, map_add, map_add]
    | tmul c m =>
      rw [patch, chart_tmul, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
        map_smul, restrict_apply, transition, transition, LinearMap.lTensor_tmul,
        LinearMap.restrictScalars_apply, map_smul, restrict_apply]

def restrictArrow (f : Arrow (realize hs X) (realize hs Y)) : Family X Y where
  lin := restrictLin (X := X) (Y := Y) f.lin
  hor := (criterion hs f.lin _ (restrict_agrees (X := X) (Y := Y) f.lin)).mp f.hor
  square := restrict_square (X := X) (Y := Y) f.lin

theorem restrict_onTuples (f : Family X Y) (i : s) :
    restrictLin (onTuples f) i = f.lin i := by
  apply LinearMap.ext
  intro p
  obtain ⟨t,rfl⟩ := (patch X i).surjective p
  rw [restrict_agrees, onTuples_agrees]

variable (k R) in
def fullyFaithful (hs : Ideal.span s = ⊤) : (descend k R hs).FullyFaithful where
  preimage {X Y} f := restrictArrow hs (X := X) (Y := Y) f
  map_preimage {X Y} f := by
    apply arrow_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    exact funext fun i => restrict_apply (X := X) (Y := Y) (Arrow.lin f) i m
  preimage_map {X Y} f := family_ext (funext (restrict_onTuples f))

end
end GLCCurveDescent
