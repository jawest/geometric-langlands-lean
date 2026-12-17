import GLCProjectiveEffectiveLeibniz

/-! The regular module frame reads the affine scalar differential on all sections. A polynomial numerator gives precisely its base derivative. -/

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

open GLCAffineTildeUnit RegularDR
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (d : Derivation k R R)
local notation "V" => Spec (CommRingCat.of R)
local notation "M₀" => ModuleCat.of R R

def extract (U : (V).Opens) : Sec (tilde M₀) U ≃ₗ[Γ(V,U)] Γ(V,U) :=
  sections (R := R) (op U)

theorem extract_num (U : (V).Opens) (m : R) :
    extract U (numerator M₀ U m) = StructureSheaf.toOpen R U m := by
  apply Subtype.ext
  funext p
  exact atPrime_numerator p.1 m

theorem extract_one (U : (V).Opens) (a : Γ(V,U)) :
    extract U (a • numerator M₀ U 1) = a := by
  rw [map_smul, extract_num, map_one, smul_eq_mul, mul_one]

theorem extract_op (U : (V).Opens) (a : Γ(V,U)) :
    extract U ((localOp d 0).app U (a • numerator M₀ U 1)) = scalarD d U a := by
  have h : a • numerator M₀ U 1 = (extract U).symm a :=
    (extract U).eq_symm_apply.mpr (extract_one U a)
  rw [h]
  change extract U ((affine d).app U _ + StructureSheaf.toOpen R U 0 • _) = _
  rw [map_zero, zero_smul, add_zero]
  rfl

theorem scalar_num (U : (V).Opens) (m : R) :
    scalarD d U (StructureSheaf.toOpen R U m) = StructureSheaf.toOpen R U (d m) := by
  change extract U ((affine d).app U ((extract U).symm _)) = _
  rw [← extract_num, LinearEquiv.symm_apply_apply, on_numerator, extract_num]

theorem scalar_mul (U : (V).Opens) (a b : Γ(V,U)) :
    scalarD d U (a*b) = b * scalarD d U a + a * scalarD d U b := by
  apply Subtype.ext
  funext p
  change (scalarD d U (a*b)).val p =
    b.val p * (scalarD d U a).val p + a.val p * (scalarD d U b).val p
  rw [scalar_germ, scalar_germ, scalar_germ]
  exact (Derivation.leibniz (germ d p.1) (a.val p) (b.val p)).trans (add_comm _ _)

end
end GLC1.ProjectiveLine.KUniversal
