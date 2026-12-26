import GLCJetTowerArrows
import Mathlib.CategoryTheory.Equivalence

/-! Fix the principal cover and coordinates once. Each object supplies
its own module, rank and bases. Morphisms need not preserve those bases. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Cat
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 230000

structure Atlas (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (s : Set R) (A : s → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)] where
  finite : Finite s
  spans : Ideal.span s = ⊤
  loc : ∀ i, IsLocalization.Away i.val (A i)
  chart : ∀ i, ChartComparison.Chart k (A i)

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (U : Atlas k R s A)

structure Framed where
  M : Type
  [add : AddCommGroup M]
  [moduleR : Module R M]
  m : Type
  [fin : Fintype m]
  [dec : DecidableEq m]
  frame : ∀ i, A i ⊗[R] M ≃ₗ[A i] (m → A i)

attribute [instance] Framed.add Framed.moduleR Framed.fin Framed.dec

def cover (B : Framed (R := R) (A := A)) : Cover k R B.M B.m s A :=
  ⟨U.finite,U.spans,U.loc,U.chart,B.frame⟩

structure Conn (V : Atlas k R s A) where
  base : Framed (R := R) (A := A)
  op : FlatOp k R base.M

structure JetsObj (V : Atlas k R s A) where
  base : Framed (R := R) (A := A)
  system : System k R base.M

variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [Module R M] [Module R N] [Module R L]

theorem h_id {C D : FlatOp k R M} (h : C = D) :
    Horizontal C.op D.op LinearMap.id := by
  subst D
  intro x
  rw [LinearMap.lTensor_id]
  rfl

theorem h_comp {C : FlatOp k R M} {D : FlatOp k R N} {E : FlatOp k R L}
    {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hf : Horizontal C.op D.op f) (hg : Horizontal D.op E.op g) :
    Horizontal C.op E.op (g.comp f) := by
  intro x
  rw [LinearMap.comp_apply,hg,hf,LinearMap.lTensor_comp_apply]

instance connCat : Category (Conn U) where
  Hom X Y := {f : X.base.M →ₗ[R] Y.base.M // Horizontal X.op.op Y.op.op f}
  id X := ⟨LinearMap.id,h_id (C := X.op) rfl⟩
  comp f g := ⟨g.val.comp f.val,h_comp f.property g.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

include U in
theorem j_id (B : Framed (R := R) (A := A)) {T W : System k R B.M} (h : T = W) :
    ∀ d, Square T W LinearMap.id d :=
  (extract_horizontal (cover U B) (cover U B) T W LinearMap.id).mp
    (h_id (congrArg (extract (cover U B)) h))

instance jetsCat : Category (JetsObj U) where
  Hom X Y := {f : X.base.M →ₗ[R] Y.base.M // ∀ d, Square X.system Y.system f d}
  id X := ⟨LinearMap.id,j_id U X.base (T := X.system) rfl⟩
  comp {X Y Z} f g := ⟨g.val.comp f.val,
    (extract_horizontal (cover U X.base) (cover U Z.base) _ _ _).mp
      (h_comp ((extract_horizontal (cover U X.base) (cover U Y.base) _ _ _).mpr f.property)
        ((extract_horizontal (cover U Y.base) (cover U Z.base) _ _ _).mpr g.property))⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

end
end GLCJet.Tower.Cat
