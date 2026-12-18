import GLCProjectiveCotangentUniversal

/-! Naturality on independent targets. Postcomposition of the universal factor corresponds exactly to postcomposition on all values of the derivation. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "Z" => space (Base k)
local notation "F₀" => glued (form (1 : Bˣ))

variable {k} {M N : (space (Base k)).Modules}

def factor (d : Relative k M) : F₀ ⟶ M := (universal k d).exists.choose

theorem factor_app (d : Relative k M) (U : (Z).Opens) (a : Γ(Z,U)) :
    (factor d).val.app (op U) ((signedD k).app U a) = d.app U a :=
  (universal k d).exists.choose_spec U a

theorem natural (d : Relative k M) (e : Relative k N) (f : M ⟶ N) :
    factor e = factor d ≫ f ↔ ∀ U a, e.app U a = f.val.app (op U) (d.app U a) := by
  constructor
  · intro eq U a
    rw [← factor_app, eq, ← factor_app d]
    rfl
  · intro h
    apply (universal k e).unique (factor_app e)
    intro U a
    rw [h, ← factor_app d]
    rfl

theorem factor_id : factor (signedD k) = 𝟙 _ :=
  (universal k (signedD k)).unique (factor_app _) (fun _ _ => rfl)

end
end GLC1.ProjectiveLine.Cotangent
