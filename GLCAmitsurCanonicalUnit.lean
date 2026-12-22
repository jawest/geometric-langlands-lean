import GLCAmitsurCanonicalDiagram

/-! Compare canonical positive tensor stages with the existing
unaugmented Amitsur bicomplex, and transfer the unit quasi-isomorphism. -/
open CategoryTheory TensorProduct
open scoped TensorProduct BigOperators
namespace GLCAmitsurCanonicalUnit
open GLCAmitsurCofaceAlgebra GLCAmitsurSignedFaces GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ

theorem coefficientTensor_natural {M N : ModuleCat.{u} A} (f : M ⟶ N) (n : ℕ) :
    (GLCAmitsurAllDegrees.termMap A B f n).comp (coefficientTensor A B M n).toLinearMap =
      (coefficientTensor A B N n).toLinearMap.comp (f.hom.lTensor (power A B n)) := by
  induction n with
  | zero =>
    apply TensorProduct.ext'
    intro a x
    change f (a • x) = a • f x
    exact map_smul f.hom a x
  | succ n ih =>
    apply TensorProduct.ext'
    intro p x
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p r hp hr => simp only [TensorProduct.add_tmul, map_add, hp, hr]
    | tmul b p =>
      change GLCAmitsurAllDegrees.termMap A B f (n+1)
        (coefficientTensor A B M (n+1) ((b ⊗ₜ[A] p) ⊗ₜ[A] x)) =
        coefficientTensor A B N (n+1) ((b ⊗ₜ[A] p) ⊗ₜ[A] f x)
      rw [coefficientTensor_succ, coefficientTensor_succ]
      exact congrArg (fun y => b ⊗ₜ[A] y) (LinearMap.congr_fun ih (p ⊗ₜ[A] x))

variable (X : GLCAmitsurCohomologyRows.Complex A)
local notation "U" => GLCAmitsurAugmentation.bicomplex A B X
local notation "V" => GLCAmitsurCohomologyRows.bicomplex (diagram (B := B) X)

/-- Vertical comparison for one positive stage. -/
def columnIso (p : ℕ) : obj (B := B) X p ≅ (U).X p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (coefficientTensor A B (X.X q) (p+1)).toModuleIso) (by
      intro i j h
      have hj : i+1=j := h
      subst j
      rw [GLCAmitsurAugmentation.vertical]
      apply ModuleCat.hom_ext
      exact coefficientTensor_natural (X.d i (i+1)) (p+1))

theorem diagram_horizontal (p q : ℕ) :
    ((V).d p (p+1)).f q =
      ModuleCat.ofHom (algebraAlternating A B (X.X q) (p+1)) := by
  change ((CochainComplex.of (diagram (B := B) X).obj _ _).d p (p+1)).f q = _
  rw [CochainComplex.of_d]
  apply ModuleCat.hom_ext
  change ((HomologicalComplex.Hom.fAddMonoidHom q)
    (∑ i : Fin (p+2), (-1 : A)^i.val • (coface (B := B) X p i))).hom = _
  rw [map_sum]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul]
  rfl

/-- The concrete unaugmented bicomplex agrees with the canonical
positive Amitsur diagram in all bidegrees. -/
def bicomplexIso : V ≅ U :=
  HomologicalComplex.Hom.isoOfComponents (columnIso (B := B) X) (by
    intro p r h
    have hr : p+1=r := h
    subst r
    apply HomologicalComplex.hom_ext
    intro q
    change (columnIso (B := B) X p).hom.f q ≫ ((U).d p (p+1)).f q =
      ((V).d p (p+1)).f q ≫ (columnIso (B := B) X (p+1)).hom.f q
    rw [GLCAmitsurAugmentation.horizontal, diagram_horizontal]
    apply ModuleCat.hom_ext
    exact (coefficientTensor_alternating A B (X.X q) (p+1)).symm)

/-- The unit map is the already checked augmentation after the actual
canonical identification of bicomplexes. -/
def unit : X ⟶ GLCAmitsurEffectiveTotal.total (diagram (B := B) X) :=
  GLCAmitsurAugmentation.augmentation A B X ≫
    ((HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up).mapIso
      (bicomplexIso (B := B) X)).inv

theorem unit_quasiIso [Module.FaithfullyFlat A B] :
    QuasiIso (unit (B := B) X) := by
  unfold unit
  letI := GLCAmitsurAugmentation.augmentation_quasiIso A B X
  infer_instance

end
end GLCAmitsurCanonicalUnit
