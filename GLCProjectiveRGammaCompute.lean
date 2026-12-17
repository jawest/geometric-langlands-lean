import GLCProjectiveRGammaPointwise
import GLCProjectiveRGammaReplacement
import GLCProjectiveRGammaPreserves

/-! Pointwise derived global sections for any replacement by a nonnegative complex of Γ-acyclic sheaves. The unit is the given comparison after taking sections. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open TopologicalSpace Cohomology CochainComplex
variable {X : TopCat.{u}} {K L : CochainComplex (Ab X) ℤ}

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cohomology.enough

abbrev value (X : TopCat.{u}) := gamma X ⋙ Q

theorem value_homotopy (f g : K ⟶ L) (h : Homotopy f g) :
    (value X).map f = (value X).map g :=
  HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy
    ((Augmentation.sections X).mapHomotopy h)

variable (L) [L.IsStrictlyGE 0]
theorem sections_unit (a : Good L) : QuasiIso ((gamma X).map (unit L)) := by
  letI := nonnegative L
  apply preserves (unit L) 0 0 a _ (unit_quasi L)
  intro i
  haveI := term_injective L i
  exact inj_vanish _

def sectionComparison (a : Good L) : (value X).obj L ≅ (value X).obj (injectives L) := by
  haveI := sections_unit L a
  exact asIso (Q.map ((gamma X).map (unit L)))

variable {L} (f : K ⟶ L) (a : Good L)
abbrev diagram (K : CochainComplex (Ab X) ℤ) :=
  CostructuredArrow.proj Q (Q.obj K) ⋙ value X

def compute : Cocone (diagram K) := by
  letI := nonnegative L
  exact (point (value X) value_homotopy (term_injective L) (f ≫ unit L)).extend
    (sectionComparison L a).inv

def computeUniversal (hf : QuasiIso f) : IsColimit (compute f a) := by
  letI := nonnegative L
  letI := unit_quasi L
  letI := hf
  exact IsColimit.extendIso (sectionComparison L a).inv
    (universal (value X) value_homotopy (term_injective L) (f ≫ unit L))

theorem compute_unit :
    (compute f a).ι.app (CostructuredArrow.mk (𝟙 (Q.obj K))) = (value X).map f := by
  letI := nonnegative L
  change (point (value X) value_homotopy (term_injective L) (f ≫ unit L)).ι.app
    (CostructuredArrow.mk (𝟙 (Q.obj K))) ≫ (sectionComparison L a).inv = _
  rw [point_unit, (value X).map_comp, Category.assoc]
  exact (congrArg (fun u => (value X).map f ≫ u) (sectionComparison L a).hom_inv_id).trans
    (Category.comp_id _)

theorem exists_at (K : CochainComplex (Ab X) ℤ) [K.IsStrictlyGE 0] :
    CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt Q (value X) (Q.obj K) := by
  letI := nonnegative K
  letI := unit_quasi K
  exact ⟨⟨⟨_, universal (value X) value_homotopy (term_injective K) (unit K)⟩⟩⟩

end
end GLC1.ProjectiveLine.Cartier.RGamma
