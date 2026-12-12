import GLCMappingSimplicial
import GLCMappingUnitHomology
import Mathlib.Algebra.Homology.Double

/-!
# Tests of the simplicial mapping module and its truncation
-/

open CategoryTheory Limits ComplexShape
set_option warningAsError true

namespace GLCFoundations

variable (k : Type*) [Field k]

/-- The field in one cohomological degree is a bounded complex. -/
noncomputable def boundedFieldSingle (i : ℤ) : (boundedFieldComplex k).FullSubcategory :=
  ⟨singleAt (ModuleCat.of k k) i, i, i, fun j hj =>
    HomologicalComplex.isZero_single_obj_X _ i (ModuleCat.of k k) j (by omega)⟩

/-- Normalize the bounded mapping module from k in degree 0 to k in degree −1. -/
noncomputable abbrev normalizedFieldMapping : ChainComplex (ModuleCat k) ℕ :=
  Abelian.DoldKan.N.obj ((boundedFieldSimplicialMapping k).obj
    (Opposite.op (boundedFieldSingle k 0), boundedFieldSingle k (-1)))

theorem normalizedFieldMapping_isZero_H0 :
    IsZero ((normalizedFieldMapping k).homology 0) :=
  (fieldMapping_isZero_homology k 0 (by decide)).of_iso
    (simplicialMappingHomologyIso k (unitComplex k) (singleAt (ModuleCat.of k k) (-1)) 0)

private noncomputable def normalizedFieldMappingH1Comparison :
    (normalizedFieldMapping k).homology 1 ≅ (fieldMapping k).homology (-1) :=
  simplicialMappingHomologyIso k (unitComplex k) (singleAt (ModuleCat.of k k) (-1)) 1

noncomputable def normalizedFieldMappingH1Iso :
    (normalizedFieldMapping k).homology 1 ≅ ModuleCat.of k k :=
  normalizedFieldMappingH1Comparison k ≪≫ fieldMappingHomologyIso k

/-- Transport the original degree −1 witness through the comparison. -/
noncomputable def normalizedFieldMappingClass : (normalizedFieldMapping k).homology 1 :=
  (normalizedFieldMappingH1Comparison k).symm.toLinearEquiv (fieldMappingClass k)

theorem normalizedFieldMappingClass_ne_zero : normalizedFieldMappingClass k ≠ 0 := by
  intro h
  apply fieldMappingClass_ne_zero k
  apply (normalizedFieldMappingH1Comparison k).symm.toLinearEquiv.injective
  rw [map_zero]
  exact h

/-- The cochain complex with the identity k → k in degrees 0 and 1. -/
noncomputable def identityDisk : CochainComplex (ModuleCat k) ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of k k)) (by decide : (up ℤ).Rel 0 1)

private theorem identityDisk_isZero_cycles : IsZero ((identityDisk k).cycles 0) := by
  haveI : IsIso ((identityDisk k).d 0 1) := by
    unfold identityDisk
    rw [HomologicalComplex.double_d _ _ (by decide : (0 : ℤ) ≠ 1)]
    infer_instance
  apply IsZero.of_mono_eq_zero ((identityDisk k).iCycles 0)
  rw [← cancel_mono ((identityDisk k).d 0 1), HomologicalComplex.iCycles_d, zero_comp]

/-- Good truncation keeps only the kernel of the identity at zero.
All the strictly negative terms were already zero. -/
theorem identityDisk_goodTruncation_isZero :
    IsZero ((identityDisk k).truncLE' embeddingDownNat) := by
  rw [IsZero.iff_id_eq_zero]
  ext1 n
  apply IsZero.eq_of_src
  cases n with
  | zero =>
    have hb : embeddingDownNat.BoundaryLE 0 :=
      embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide) (by
        intro i
        change -(i : ℤ) ≠ 1
        omega)
    exact (identityDisk_isZero_cycles k).of_iso
      ((identityDisk k).truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl hb)
  | succ n =>
    apply IsZero.of_mono (((identityDisk k).truncLE'ToRestriction embeddingDownNat).f (n + 1))
    exact HomologicalComplex.isZero_double_X (𝟙 (ModuleCat.of k k))
      (by decide : (up ℤ).Rel 0 1) (-(↑(n + 1) : ℤ)) (by omega) (by omega)

/-- Brutal truncation instead keeps the entire copy of k at zero. -/
noncomputable def identityDisk_brutalXZeroIso :
    ((identityDisk k).restriction embeddingDownNat).X 0 ≅ ModuleCat.of k k :=
  HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of k k)) (by decide : (up ℤ).Rel 0 1)

theorem identityDisk_brutalXZero_not_isZero :
    ¬ IsZero (((identityDisk k).restriction embeddingDownNat).X 0) := by
  intro h
  have hz := h.of_iso (identityDisk_brutalXZeroIso k).symm
  have he := hz.eq_of_src (𝟙 (ModuleCat.of k k)) 0
  have h10 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom 1) he
  simp at h10

end GLCFoundations
