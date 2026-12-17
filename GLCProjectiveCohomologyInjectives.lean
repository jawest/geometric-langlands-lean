import GLCProjectiveCohomologySections
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! Supply enough injectives for abelian sheaves on a small space, using exact filtered colimits in abelian groups. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

private theorem groups : IsGrothendieckAbelian.{u} AddCommGrp.{u} where
  hasSeparator := by
    refine ⟨⟨AddCommGrp.of (ULift.{u} ℤ), (isSeparator_iff_faithful_coyoneda_obj _).mpr ?_⟩⟩
    exact CategoryTheory.Functor.Faithful.of_iso AddCommGrp.coyonedaObjIsoForget.symm

theorem enough (X : TopCat.{u}) : EnoughInjectives (Ab X) := by
  letI := groups.{u}
  letI : IsGrothendieckAbelian.{u} (Ab X) := inferInstance
  infer_instance

end
end GLC1.ProjectiveLine.Cohomology
