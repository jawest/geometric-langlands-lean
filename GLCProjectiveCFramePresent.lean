import GLCProjectiveCFrameAutomatic
import GLCProjectiveCFrameNormalized

/-! The normalized gauge recovers regular signed potentials for the original pair of frames. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)

open NilGauge Cotangent Cohomology
open Effective (forgetMap)
variable {S F : (space (Base k)).Modules}
    (d : underlying S ⟶ underlying F) (hd : Connection (signedD k) d)

include hd in
theorem present (f : Frames S) {u v : Aˣ} (e : transition f = product u⁻¹ v) :
    ∃ (h : Compatible (transition f) (potentials u⁻¹ v)) (c : F ≅ glued (form (transition f))),
      d ≫ forgetMap c.hom = forgetMap (realize f).hom ≫ nabla k h := by
  have h : Compatible (transition f) (potentials u⁻¹ v) := by
    rw [compatible_iff,e,logarithmic_product]
  obtain ⟨c,hc⟩ := automatic d hd (realize f ≪≫ onLine e)
  have H := Cubic.horizontal k h e
  refine ⟨h,c ≪≫ (onForms e).symm,?_⟩
  unfold forgetMap at *
  rw [Iso.trans_hom, Functor.map_comp, Category.assoc] at hc
  rw [Iso.trans_hom,Iso.symm_hom,Functor.map_comp,← Category.assoc,hc,← H,
    Category.assoc,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,
    Category.comp_id]

end
end GLC1.ProjectiveLine.CFrame
