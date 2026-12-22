import GLCAmitsurCanonicalFunctor

/-! Faithfully flat strict first-quadrant totalization detects vertex quasi-isomorphisms. -/
open CategoryTheory
namespace GLCAmitsurTotalDetect
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows GLCAmitsurEffectiveTotal
  GLCAmitsurTotalNaturality GLCAmitsurNormalizedCoassoc
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

theorem standardExtend_quasiIso_iff {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] {ι : Type v} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} A) c} (f : K ⟶ L) :
    QuasiIso (((ModuleCat.extendScalars (algebraMap A S)).mapHomologicalComplex c).map f) ↔
      QuasiIso f := by
  let F := ModuleCat.extendScalars (algebraMap A S)
  letI : F.Additive := GLCFaithfullyFlatComplex.standard_additive A S
  letI : F.PreservesHomology := GLCFaithfullyFlatComplex.standard_homology A S
  letI : F.ReflectsIsomorphisms := ⟨fun g hg => by
    letI : IsIso ((GLCFaithfullyFlatComplex.extend A S).map g) :=
      (NatIso.isIso_map_iff (GLCFaithfullyFlatComplex.standardCompare A S) g).mpr hg
    exact (GLCFaithfullyFlatComplex.extend_reflects_iso A S).reflects g⟩
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f F

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : Diagram A B}
attribute [local instance] GLCAmitsurTotal.upNatSigns

/-- For strict cartesian data on a faithfully flat cover, a map of totals
is a quasi-isomorphism exactly when the genuine vertex map is. -/
theorem totalMap_quasiIso_iff_vertex [Module.FaithfullyFlat A B]
    (hD : Cartesian D) (hE : Cartesian E) (f : Map D E) :
    QuasiIso (totalMap f) ↔ QuasiIso (stageMap f 0) := by
  letI : Module.FaithfullyFlat A (power A B 1) :=
    Module.FaithfullyFlat.of_linearEquiv A B (vertexRing A B).symm.toLinearEquiv
  letI := totalCounit_quasiIso D hD.1 hD.2
  letI := totalCounit_quasiIso E hE.1 hE.2
  rw [← standardExtend_quasiIso_iff (S := power A B 1) (totalMap f),
    ← quasiIso_iff_comp_right _ (totalCounit E), totalCounit_natural,
    quasiIso_iff_comp_left]

end
end GLCAmitsurTotalDetect
