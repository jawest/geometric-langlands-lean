import GLCProjectiveCubicGauge
import GLCProjectiveEffectiveRecover

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! The two polynomial charts over the thickened base and the actual
matching sheaf with prescribed invertible overlap weights. -/
variable (R)
def res : Side.{u} → (R[X] →+* LaurentPolynomial R)
  | .zero => toLaurent
  | .infinity => invert.toRingEquiv.toRingHom.comp toLaurent

local notation "B" => LaurentPolynomial R
local notation "A" => Spec (CommRingCat.of R[X])
local notation "W" => Spec (CommRingCat.of (LaurentPolynomial R))
local notation "M" => ModuleCat.of R[X] R[X]
local notation "N" => ModuleCat.of (LaurentPolynomial R) (LaurentPolynomial R)
local notation "j" i => Spec.map (CommRingCat.ofHom (res R i))

def flipIso : W ≅ W := Scheme.Spec.mapIso (invert (R := R)).toRingEquiv.toCommRingCatIso.op

theorem reversed : (flipIso R).hom ≫ (j Side.zero) = (j Side.infinity) := by
  change Spec.map (CommRingCat.ofHom (invert (R := R)).toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  rfl

instance first_open : IsOpenImmersion (j Side.zero) :=
  IsOpenImmersion.of_isLocalization (S := B) (X : R[X])

def opening (i : Side.{u}) := (j i)
instance opening_open (i : Side.{u}) : IsOpenImmersion (opening R i) := by
  unfold opening
  cases i
  · exact first_open R
  · rw [← reversed]
    infer_instance

def glue : Scheme.GlueData.{u} := datum (j Side.zero) (flipIso R)
def space : Scheme.{u} := (glue R).glued
def chart (i : Side.{u}) : A ⟶ space R := (glue R).ι i
instance chart_open (i : Side.{u}) : IsOpenImmersion (chart R i) :=
  (glue R).ι_isOpenImmersion i

theorem covers (x : space R) : ∃ i : Side.{u}, ∃ y : A, (chart R i).base y = x :=
  (glue R).ι_jointly_surjective x

theorem square : IsPullback (j Side.zero) (j Side.infinity)
    (chart R Side.zero) (chart R Side.infinity) := by
  rw [← reversed]
  exact overlap _ _

def common : W ⟶ space R := (j Side.zero) ≫ chart R Side.zero

theorem route (i : Side.{u}) : (j i) ≫ chart R i = common R := by
  cases i
  · rfl
  · exact (square R).w.symm

abbrev Weights := Side.{u} → (LaurentPolynomial R)ˣ
def arm (i : Side.{u}) := (push (chart R i)).obj (tilde M)
def tip := (push (common R)).obj (tilde N)
variable {R} (t : Weights R)

def boundary (i : Side.{u}) : arm R i ⟶ tip R :=
  bring (chart R i) (j i) (common R) (route R i) (Effective.edge (res R i) (t i))

def glued : (space R).Modules := Effective.pairs (boundary t)

def toCommon (i : Side.{u}) : (pull (opening R i)).obj (tilde M) ≅ tilde N :=
  Effective.edgeIso (res R i) (t i)

def chartIso (i : Side.{u}) : (pull (chart R i)).obj (glued t) ≅ tilde M :=
  Effective.recover (chart R) (opening R) (common R) (route R) (square R) (toCommon t) i

def readOverlap (i : Side.{u}) :=
  Charts.onOverlap (chart R i) (j i) (common R) (route R i) (chartIso t i)

theorem recovery :
    (readOverlap t Side.zero).hom ≫ (toCommon t Side.zero).hom =
    (readOverlap t Side.infinity).hom ≫ (toCommon t Side.infinity).hom :=
  Effective.agrees (chart R) (opening R) (common R) (route R) (square R) (toCommon t)

end
end GLC1.ProjectiveLine.Cubic
