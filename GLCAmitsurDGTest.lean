import GLCAmitsurDGSpace
import GLCAmitsurSimplicialTest

/-! Check the retraction and the actual degree-two class on the
twice shifted three-term Koszul example. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open GLCAmitsurDG GLCAmitsurBoundedTest GLCAmitsurAllTest
open GLCAmitsurSimplicialTest
open CategoryTheory.Abelian.DoldKan (N)
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurDGTest
attribute [local instance] HasDerivedCategory.standard lower upper connective

theorem stationary : Strong (embed source T B) (project source T ε) :=
  deformation source T ε unital

def seen : (N.obj (dg source T)).homology 2 :=
  homologyMap (N.map (project source T ε)) 2 torsion

theorem returns : homologyMap (N.map (embed source T B)) 2 seen = torsion := by
  rw [seen,dgH_map source T ε unital,projection_map source T ε unital]
  exact GLCAmitsurLong.cancel_inv _ _

theorem nonzero : seen ≠ 0 := by
  intro h
  apply GLCAmitsurAllTest.nonzero
  exact returns.symm.trans (by rw [h,map_zero])

theorem order_two : seen + seen = 0 := by
  unfold seen
  rw [← map_add,GLCAmitsurAllTest.order_two,map_zero]

theorem reads :
    ordinary source T ε unital 4 free_terms (𝟙 source) 2 seen =
      Q.map arrow ≫ (GLCAmitsurAll.transport T 2).hom := by
  rw [seen,commutes]
  change inv (Q.map (𝟙 source)) ≫ GLCAmitsurAll.comparison ε unital gap 4 free_terms torsion = _
  rw [← cancel_epi (Q.map (𝟙 source)),IsIso.hom_inv_id_assoc,Q.map_id,
    Category.id_comp,computes]

abbrev action : dg source T ⟶ dg source T :=
  (DK GLCBoundedKoszul.R).map (GLCFoundations.precompose (G := T) r)

theorem square :
    GLCAmitsurLong.pre r T B ≫ project source T ε = project source T ε ≫ action := by
  have e := project_natural r (𝟙 T) ε
  rw [GLCFoundations.postcompose_id,Category.comp_id] at e
  have a : GLCAmitsurRoof.restrict (𝟙 T) = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  rw [a] at e
  exact e

theorem invariant : homologyMap (N.map action) 2 seen = seen := by
  have h := congrArg (fun f => homologyMap (N.map f) 2) square
  dsimp only at h
  rw [N.map_comp,N.map_comp,homologyMap_comp,homologyMap_comp] at h
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.symm) torsion
  change homologyMap (N.map action) 2 seen =
    homologyMap (N.map (project source T ε)) 2
      (homologyMap (GLCAmitsurAll.chain r T B) 2 torsion) at e
  rw [fixes] at e
  exact e

end GLCAmitsurDGTest
