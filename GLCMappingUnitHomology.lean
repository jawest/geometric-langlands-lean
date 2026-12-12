import GLCMappingUnitDerived
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology of the free rank-one mapping complex

Evaluation computes every cohomology degree of the actual mapping
complex and is compatible with the ordinary derived-category
cohomology functor. The negative-degree field example is realized as
a specific nonzero element of Mathlib's homology module.
-/

open CategoryTheory Limits
open CochainComplex.HomComplex
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R]

/-- Evaluation at one computes the cohomology of the mapping complex,
naturally in the target in every integer degree. -/
noncomputable def mappingUnitHomologyNatIso (n : ℤ) :
    mappingInTarget R (unitComplex R) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n :=
  isoWhiskerRight (mappingUnitNatIso R) _ ≪≫ Functor.leftUnitor _

/-- On a presented complex, the cohomology of the localized mapping
functor agrees with that of the original chain-level mapping complex. -/
noncomputable def mappingUnitLocalizedHomologyNatIso [HasDerivedCategory (ModuleCat R)] (n : ℤ) :
    (DerivedCategory.Q ⋙ derivedMappingUnit R) ⋙ DerivedCategory.homologyFunctor (ModuleCat R) n ≅
      mappingInTarget R (unitComplex R) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n :=
  isoWhiskerRight (derivedMappingUnit_fac R) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors (ModuleCat R) n)

variable (k : Type*) [Field k]

private noncomputable abbrev minusOneTarget := singleAt (ModuleCat.of k k) (-1)

/-- The mapping complex from the degree-zero field to the degree-minus-one field. -/
noncomputable abbrev fieldMapping : CochainComplex (ModuleCat k) ℤ :=
  linearHomComplex k (unitComplex k) (minusOneTarget k)

/-- The one-term field test has a one-dimensional cohomology group
in degree minus one. -/
noncomputable def fieldMappingHomologyIso :
    (fieldMapping k).homology (-1) ≅ ModuleCat.of k k :=
  (mappingUnitHomologyNatIso k (-1)).app (minusOneTarget k) ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ (-1) (ModuleCat.of k k)

/-- The same one-dimensional group is obtained after ordinary localization. -/
noncomputable def localizedFieldMappingHomologyIso [HasDerivedCategory (ModuleCat k)] :
    (DerivedCategory.homologyFunctor (ModuleCat k) (-1)).obj
      ((derivedMappingUnit k).obj (DerivedCategory.Q.obj (minusOneTarget k))) ≅
        ModuleCat.of k k :=
  (mappingUnitLocalizedHomologyNatIso k (-1)).app (minusOneTarget k) ≪≫
    fieldMappingHomologyIso k

/-- Every other cohomology group of the one-term field test is zero. -/
theorem fieldMapping_isZero_homology (n : ℤ) (hn : n ≠ -1) :
    IsZero ((fieldMapping k).homology n) :=
  (HomologicalComplex.isZero_single_obj_homology _ (-1) (ModuleCat.of k k) n hn).of_iso
    ((mappingUnitHomologyNatIso k n).app (minusOneTarget k))

private theorem fieldMapping_d_eq_zero (i j : ℤ) :
    (fieldMapping k).d i j = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change δ i j z = 0
  by_cases hj : i + 1 = j
  · by_cases hi : i = -1
    · exact offDegree_eq_zero _ (show j ≠ -1 by omega) _
    · rw [offDegree_eq_zero _ hi z, δ_zero]
  · exact δ_shape _ _ hj _

private noncomputable def fieldMappingClassIso :
    (fieldMapping k).X (-1) ≅ (fieldMapping k).homology (-1) :=
  ((fieldMapping k).iCyclesIso (-1) 0 (ComplexShape.next_eq' _ (by decide : (ComplexShape.up ℤ).Rel (-1) 0))
      (fieldMapping_d_eq_zero k (-1) 0)).symm ≪≫
    (fieldMapping k).isoHomologyπ (-2) (-1) (ComplexShape.prev_eq' _ (by decide : (ComplexShape.up ℤ).Rel (-2) (-1)))
      (fieldMapping_d_eq_zero k (-2) (-1))

/-- The class of the previously constructed cycle in Mathlib's homology. -/
noncomputable def fieldMappingClass : (fieldMapping k).homology (-1) :=
  (fieldMappingClassIso k).hom.hom (witness (ModuleCat.of k k))

theorem fieldMappingClass_ne_zero : fieldMappingClass k ≠ 0 := by
  intro h
  have h' := congrArg (fun x => (fieldMappingClassIso k).inv.hom x) h
  change (fieldMappingClassIso k).inv.hom
    ((fieldMappingClassIso k).hom.hom (witness (ModuleCat.of k k))) =
      (fieldMappingClassIso k).inv.hom 0 at h'
  have hX : 𝟙 (ModuleCat.of k k) ≠ 0 := by
    intro hX
    have eval := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom 1) hX
    simp at eval
  apply witness_not_zero _ hX
  change ((fieldMappingClassIso k).hom ≫ (fieldMappingClassIso k).inv).hom
    (witness (ModuleCat.of k k)) = _ at h'
  simpa using h'

end GLCFoundations
