import GLCAmitsurCanonicalUnit

/-! Canonical positive Amitsur diagrams satisfy the strict cartesian
conditions, via actual relative scalar-extension adjoints. -/
open CategoryTheory TensorProduct
open scoped TensorProduct ChangeOfRings
namespace GLCAmitsurCanonicalCartesian
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows GLCAmitsurCanonicalDiagram
  GLCAmitsurStageComplex GLCAmitsurStageCohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (X : Complex A)
local notation "D" => diagram (B := B) X

/-- The reconstructed stage scalar action agrees with the usual
left action on the extension tensor. -/
def tensorStageIso (p q : ℕ) :
    stageObjAt D p q ≅
      ModuleCat.of (power A B (p+1)) (power A B (p+1) ⊗[A] X.X q) := by
  let e : stageObjAt D p q ≃ₗ[power A B (p+1)]
      ModuleCat.of (power A B (p+1)) (power A B (p+1) ⊗[A] X.X q) :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by
        change actionAt D p q r z = r • z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, smul_add, hx, hy]
        | tmul b x => rfl }
  exact e.toModuleIso

/-- The component of the canonical adjoint is relative base-change
cancellation, between the exact stage module isomorphisms. -/
def adjointIso (p : ℕ) (i : Fin (p+2)) (q : ℕ) :
    (extendCoface (A := A) (B := B) p i).obj (stageObjAt D p q) ≅ stageObjAt D (p+1) q := by
  let P := power A B (p+1)
  let Q := power A B (p+2)
  letI : Algebra P Q := (face A B (p+1) i).toAlgebra
  letI : IsScalarTower A P Q := IsScalarTower.of_algebraMap_eq'
    ((face A B (p+1) i).comp_algebraMap.symm)
  exact (extendCoface p i).mapIso (tensorStageIso (B := B) X p q) ≪≫
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A P Q Q (X.X q)).toModuleIso ≪≫
    (tensorStageIso (B := B) X (p+1) q).symm

theorem adjoint_eq_iso (p : ℕ) (i : Fin (p+2)) (q : ℕ) :
    (stageAdjoint D p i).f q = (adjointIso X p i q).hom := by
  let P := power A B (p+1)
  let Q := power A B (p+2)
  letI : Algebra P Q := (face A B (p+1) i).toAlgebra
  let adj := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
  apply (adj.homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let e := tensorStageIso (B := B) X p q
  have hs := (ModuleCat.epi_iff_surjective e.inv).mp (show Epi e.inv from inferInstance)
  obtain ⟨z,rfl⟩ := hs z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
      ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
    change (stageAdjoint D p i).f q ((1 : Q) ⊗ₜ[P] (b ⊗ₜ[A] x)) =
      (adjointIso X p i q).hom ((1 : Q) ⊗ₜ[P] (b ⊗ₜ[A] x))
    rw [stageAdjoint_unit]
    change face A B (p+1) i b ⊗ₜ[A] x = (b • (1 : Q)) ⊗ₜ[A] x
    rw [Algebra.smul_def, mul_one]
    rfl

theorem adjoint_isIso (p : ℕ) (i : Fin (p+2)) : IsIso (stageAdjoint D p i) := by
  haveI (q : ℕ) : IsIso ((stageAdjoint D p i).f q) := by
    rw [adjoint_eq_iso]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The canonical diagram can be viewed in the strict cartesian
full subcategory, without a quasi-isomorphism hypothesis. -/
def cartesian : (GLCAmitsurTotalNaturality.Cartesian (A := A) (B := B)).FullSubcategory :=
  ⟨D, ⟨fun p => by letI := adjoint_isIso (B := B) X p 0; infer_instance,
    by letI := adjoint_isIso (B := B) X 0 1; infer_instance⟩⟩

end
end GLCAmitsurCanonicalCartesian
