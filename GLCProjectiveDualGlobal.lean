import GLCProjectiveEffectiveRecover
import GLCProjectiveDualGlue
import GLCProjectiveDualTransport

/-! Transport the actual abelian-sheaf connection to the chart Kähler presentation and verify both restrictions on arbitrary opens. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "M" => ModuleCat.of A (Ω[A⁄K])
local notation "N" => ModuleCat.of B (Ω[B⁄K])
local notation "O₀" => ModuleCat.of A A
local notation "O₁" => ModuleCat.of B B
local notation "V" => Spec (CommRingCat.of A)
local notation "W" => Spec (CommRingCat.of B)

open Cohomology
variable {k} {b : Bool} (x : Line k .geometric b)

def chartRestriction (i : Side.{u}) : (pull (chart k i)).obj (target x) ≅ tilde M :=
  (pull (chart k i)).mapIso (comparison x).symm ≪≫
    chartIso k (formUnit x) i ≪≫ chartIsoK k i

/-- The ELine connection with values in matching sections of the chart Kähler modules. -/
def connectionK : underlying (sectionsLine x) ⟶ underlying (target x) :=
  nabla x ≫ forgetMap (comparison x).hom

theorem connection_chart (U : (space k).Opens) (s : Sec (sectionsLine x) U) (i : Side.{u}) :
    (pr (kBoundary x) i).val.app (op U) ((connectionK x).val.app (op U) s) =
      chartK x i (chart k i ⁻¹ᵁ U) ((proj k (lineUnit x) i).val.app (op U) s) :=
  converted_chart (boundary k (lineUnit x)) (boundary k (formUnit x)) (kBoundary x)
    (chartChange k) (commonChange k) (commutes x) (pieces x) (middle x) (horizontal x) U s i

theorem connection_overlap (i : Side.{u}) (U : (V).Opens) (s : Sec (tilde O₀) U) :
    (kEdge x i).val.app (op U) (chartK x i U s) =
      commonK x ((j i) ⁻¹ᵁ U) ((edge (res k i) (lineUnit x i)).val.app (op U) s) := by
  have h := congrArg (fun f : tilde O₀ ⟶ (push (j i)).obj (tilde N) =>
    f.val.app (op U) ((chartOp x i).app U s)) (edge_square x i)
  refine h.trans ?_
  exact congrArg ((commonIsoK k).hom.val.app (op ((j i) ⁻¹ᵁ U))) (covariance x i U s)

end
end GLC1.ProjectiveLine.DualForms
