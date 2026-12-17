import GLCProjectiveRGammaCompute
import Mathlib.Topology.Sheaves.Functors

/-! Direct image of abelian sheaves along a homeomorphism is an equivalence. In particular its action on complexes preserves quasi-isomorphisms. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open TopologicalSpace Cohomology
variable {X Y : TopCat.{u}}

abbrev direct (f : X ⟶ Y) : Ab X ⥤ Ab Y := TopCat.Sheaf.pushforward AddCommGrp.{u} f

instance direct_add (f : X ⟶ Y) : (direct f).Additive where
  map_add := by intros; rfl

private def undo (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) :
    direct f ⋙ direct g ≅ 𝟭 (Ab X) := by
  change direct (f ≫ g) ≅ _
  rw [h]
  exact Iso.refl _

def equivalence (e : X ≅ Y) : Ab X ≌ Ab Y :=
  CategoryTheory.Equivalence.mk (direct e.hom) (direct e.inv)
    (undo _ _ e.hom_inv_id).symm (undo _ _ e.inv_hom_id)

theorem direct_equiv (f : X ⟶ Y) (h : IsHomeomorph f) : (direct f).IsEquivalence := by
  let e : X ≅ Y := TopCat.isoOfHomeo h.homeomorph
  exact (equivalence e).isEquivalence_functor

abbrev onComplex (f : X ⟶ Y) := (direct f).mapHomologicalComplex (ComplexShape.up ℤ)

theorem exact_push (f : X ⟶ Y) (h : IsHomeomorph f)
    {A B : CochainComplex (Ab X) ℤ} (g : A ⟶ B) [QuasiIso g] :
    QuasiIso ((onComplex f).map g) := by
  haveI := direct_equiv f h
  unfold onComplex
  infer_instance

end
end GLC1.ProjectiveLine.Cartier.Original
