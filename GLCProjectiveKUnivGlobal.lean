import GLCProjectiveKUnivDerivation
import GLCProjectiveKUnivGlue
import GLCProjectiveKUnivChange
import GLCProjectiveDualGlobal

/-! The universal relative derivation on the dual-number two-chart model. Its target is the actual matching sheaf of relative Kähler modules for the trivial ELine. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

open scoped DualForms

/-- Matching sections of Ω on the two dual-number charts, with unit line transition. -/
def omega := DualForms.target (base k)

def differential : Relative k (omega k) :=
  (signedD k).map (DualForms.comparison (base k)).hom

theorem connection_value (U : (Z).Opens) (a : Γ(Z,U)) :
    (differential k).app U a =
      (DualForms.connectionK (base k)).val.app (op U) (a • unitSection k U) := rfl

theorem coordinate_basis : Free (differential k) :=
  Free.transport (signedD k) (signed_free k) (DualForms.comparison (base k))

/-- No presentation or quasi-coherence assumption on the target. -/
theorem universal {N : (space k).Modules} (δ : Relative k N) :
    ∃! u : omega k ⟶ N, ∀ U a,
      u.val.app (op U) ((differential k).app U a) = δ.app U a :=
  glue_unique (differential k) δ (coordinate_basis k)

end
end GLC1.ProjectiveLine.KUniversal
