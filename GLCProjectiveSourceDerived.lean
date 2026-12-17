import GLCProjectiveSourcePush

/-! Pointwise derived direct image at a nonnegative input. The comparison to any chosen ordinary chain model is induced by its chain isomorphism. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open DerivedCategory RGamma Cohomology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cohomology.enough

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

abbrev pushValue := onComplex f ⋙ Q

theorem push_homotopy {A B : CochainComplex (Ab X) ℤ} (a b : A ⟶ B) (h : Homotopy a b) :
    (pushValue f).map a = (pushValue f).map b :=
  HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy ((direct f).mapHomotopy h)

variable (h : IsHomeomorph f) {K : CochainComplex (Ab X) ℤ} [K.IsStrictlyGE 0]
    {L : CochainComplex (Ab Y) ℤ} (e : (onComplex f).obj K ≅ L)

include h in
def pushComparison (K : CochainComplex (Ab X) ℤ) [K.IsStrictlyGE 0] :
    (pushValue f).obj K ≅ (pushValue f).obj (injectives K) := by
  haveI := unit_quasi K
  haveI := exact_push f h (unit K)
  exact asIso (Q.map ((onComplex f).map (unit K)))

include h e in
def pushPoint : Cocone (CostructuredArrow.proj Q (Q.obj K) ⋙ pushValue f) := by
  letI := nonnegative K
  exact (point (K := K) (L := injectives K) (pushValue f) (fun a b t => push_homotopy f a b t) (term_injective K) (unit K)).extend
    ((pushComparison f h K).inv ≫ Q.map e.hom)

def pushUniversal : IsColimit (pushPoint f h e) := by
  letI := nonnegative K
  letI := unit_quasi K
  exact IsColimit.extendIso ((pushComparison f h K).inv ≫ Q.map e.hom)
    (universal (K := K) (L := injectives K) (pushValue f) (fun a b t => push_homotopy f a b t) (term_injective K) (unit K))

theorem push_unit :
    (pushPoint f h e).ι.app (CostructuredArrow.mk (𝟙 (Q.obj K))) = Q.map e.hom := by
  letI := nonnegative K
  change (point (K := K) (L := injectives K) (pushValue f) (fun a b t => push_homotopy f a b t) (term_injective K) (unit K)).ι.app
    (CostructuredArrow.mk (𝟙 (Q.obj K))) ≫ (pushComparison f h K).inv ≫ Q.map e.hom = _
  rw [point_unit]
  exact (pushComparison f h K).hom_inv_id_assoc _

end
end GLC1.ProjectiveLine.Cartier.Original
