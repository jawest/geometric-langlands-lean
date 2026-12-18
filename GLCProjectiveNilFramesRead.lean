import GLCProjectiveNilFramesLift

/-! Extract the transition equation from an actual isomorphism to the unit line. Cancelling the common overlap map needs no hypothesis about chosen chart multipliers. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

open Cubic TwoChart Cartier.Direct

variable {t : (LaurentPolynomial R)ˣ} (f : glued (line t) ≅ glued (line 1))

def ratio (i : Side.{u}) : (LaurentPolynomial R)ˣ :=
  Units.map (Cubic.res R i).toMonoidHom (Cubic.read f i) * (line t i)⁻¹

theorem commute (i : Side.{u}) :
    f.hom ≫ proj (line 1) i ≫ boundary (line 1) i =
      (proj (line t) i ≫ boundary (line t) i) ≫ center (ratio f i) := by
  rw [← Category.assoc, (read_iff f (Cubic.read f) i).mp rfl, Category.assoc, Category.assoc]
  have e : (line (1 : (LaurentPolynomial R)ˣ) i).val *
      Cubic.res R i (Cubic.read f i).val = (ratio f i).val * (line t i).val := by
    rw [show line (1 : (LaurentPolynomial R)ˣ) i = 1 by cases i <;> rfl, Units.val_one,
      one_mul,ratio,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]
    rfl
  exact congrArg (fun x => proj (line t) i ≫ x)
    (bring_natural (Cubic.chart R i) (opening R i) (common R) (route R i)
      (Effective.edge (Cubic.res R i) (line t i)) (Effective.edge (Cubic.res R i) (line 1 i))
      (Effective.scale (Cubic.read f i).val) (Effective.scale (ratio f i).val)
      (Effective.scale_square _ _ _ _ _ e))

theorem ratio_eq : ratio f Side.zero = ratio f Side.infinity := by
  have w (s : Weights R) : proj s Side.zero ≫ boundary s Side.zero =
      proj s Side.infinity ≫ boundary s Side.infinity := (Effective.pb _).w
  apply detect_center (line t) Side.zero
  rw [← commute, w, w, commute]

theorem transition :
    t = product (Cubic.read f Side.zero)⁻¹ (Cubic.read f Side.infinity) := by
  have h := ratio_eq f
  change shared (Cubic.read f Side.zero) * 1⁻¹ =
    Units.map (Cubic.res R Side.infinity).toMonoidHom (Cubic.read f Side.infinity) * t⁻¹ at h
  rw [inv_one,mul_one,eq_mul_inv_iff_mul_eq] at h
  change t = shared (Cubic.read f Side.zero)⁻¹ *
    Units.map (Cubic.res R Side.infinity).toMonoidHom (Cubic.read f Side.infinity)
  rw [← h]
  unfold shared
  rw [map_inv,inv_mul_cancel_left]

end
end GLC1.ProjectiveLine.NilFrames
