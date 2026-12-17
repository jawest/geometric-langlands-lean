import GLCProjectiveEffectiveGauge
import GLCProjectiveEffectiveRecover

/-! The original overlap unit and both chart potentials are recovered by applying the sheaf restrictions and local operators to the actual unit sections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "Z" => space k
local notation "ι" i => chart k i
local notation "M" => ModuleCat.of D D
local notation "N" => ModuleCat.of B B

variable {k} {b : Bool} (x : Line k .geometric b)
def baseSection : Sec (tilde M) ⊤ := numerator M ⊤ (1 : D)

theorem read_unit :
    (edge (res k Side.zero) (lineUnit x Side.zero)).val.app (op ⊤) (baseSection (k := k)) =
      numerator N ⊤ (transition k x.data).val := by
  rw [baseSection, edge_num, map_one, mul_one]
  rfl

theorem read_chart (i : Side.{u}) :
    (chartOp x i).app ⊤ (baseSection (k := k)) = numerator M ⊤ (coeff x i) := by
  rw [baseSection, chartOp, local_num, Derivation.map_one_eq_zero, zero_add, mul_one]

theorem read_gauge {y : Line k .geometric b} (f : x ⟶ y) (i : Side.{u}) :
    (scale (factor f i)).val.app (op ⊤) (baseSection (k := k)) = numerator M ⊤ (factor f i) := by
  rw [baseSection, scale_num, mul_one]

theorem read_injective {y : Line k .geometric b}
    (ht : edge (res k Side.zero) (lineUnit x Side.zero) =
      edge (res k Side.zero) (lineUnit y Side.zero))
    (ha : ∀ i, chartOp x i = chartOp y i) : x = y := by
  have e : transition k x.data = transition k y.data := by
    apply Units.ext
    apply GLCAffineCartier.Geometry.numerator_injective N
    rw [← read_unit x, ← read_unit y, ht]
  have a (i : Side.{u}) : coeff x i = coeff y i := by
    apply GLCAffineCartier.Geometry.numerator_injective M
    rw [← read_chart, ← read_chart, ha]
  have h₀ := congrArg TrivSqZeroExt.fst (a Side.zero)
  have h₁ := congrArg TrivSqZeroExt.fst (a Side.infinity)
  have h₂ := congrArg TrivSqZeroExt.snd (a Side.zero)
  have h₃ := congrArg TrivSqZeroExt.snd (a Side.infinity)
  have eq : forms k x.data = forms k y.data :=
    TrivSqZeroExt.ext (Prod.ext h₀ h₁) (Prod.ext h₂ h₃)
  exact (objects k b).injective (Subtype.ext (Prod.ext e eq))

end
end GLC1.ProjectiveLine.Effective
