import GLCLiftWindowObstruction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

namespace Signed
open CochainComplex
open ApexSplit (pr sec)
open FieldStages (model)

abbrev keep (x : Index) : (labels ⋙ D).obj x ⟶ thick.obj x := biprod.inl

def shrink (x : Index) : Homotopy (𝟙 (thick.obj x)) (π.app x ≫ keep x) := by
  let Y := D.obj x.1
  simpa only [comp_id,comp_zero,zero_comp,add_zero,biprod.total] using
    (Homotopy.refl ((biprod.fst : Y ⊞ disk ⟶ Y) ≫ biprod.inl)).add
      ((crush.compLeft (biprod.snd : Y ⊞ disk ⟶ disk)).compRight (biprod.inr : disk ⟶ Y ⊞ disk))

theorem vanish {x : Index} (u : L ⟶ thick.obj x) :
    u ≫ π.app x ≫ keep x ≫ pr (thick.obj x) = u ≫ pr (thick.obj x) := by
  have r := FieldStages.rigid (A:=L) (B:=model (thick.obj x))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (((shrink x).compLeft u).compRight (pr (thick.obj x)))
  simpa only [assoc,id_comp] using r.symm

theorem move {x y : Index} (f : x ⟶ y) (u : L ⟶ thick.obj x) :
    u ≫ pr (thick.obj x) ≫ (graded thick).map f =
      u ≫ thick.map f ≫ pr (thick.obj y) := by
  have r := FieldStages.rigid (A:=L) (B:=model (thick.obj y))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (((fieldCohomologyModelHomotopy (thick.obj x)).compLeft u).compRight
      (thick.map f ≫ pr (thick.obj y)))
  rw [read]
  simpa only [assoc,id_comp] using r.symm

/-- The inclusion into the first summand fails to be natural before
projection. After projection the defect vanishes by rigidity. -/
def classes : labels ⋙ D ⟶ graded thick where
  app x := keep x ≫ pr (thick.obj x)
  naturality := by
    intro x y f
    apply Sigma.hom_ext
    intro j
    let u : L ⟶ thick.obj x := FieldStages.leg F x.1 j ≫ keep x
    have a : u ≫ π.app x = FieldStages.leg F x.1 j := by
      unfold u
      rw [assoc,show keep x ≫ π.app x = 𝟙 _ from biprod.inl_fst]
      exact comp_id _
    have e := vanish (x:=y) (u ≫ thick.map f)
    rw [assoc,π.naturality_assoc,← assoc,a] at e
    refine e.trans ?_
    rw [assoc,← move]
    simp only [u,assoc,FieldStages.leg]
    rfl

theorem classes_quasi (x : Index) : QuasiIso (classes.app x) := by
  haveI := quasi x
  haveI : QuasiIso (keep x) := by
    rw [← quasiIso_iff_comp_right _ (π.app x),show keep x ≫ π.app x = 𝟙 _ from biprod.inl_fst]
    infer_instance
  haveI := proj_quasi (thick.obj x)
  exact quasiIso_comp (keep x) (pr (thick.obj x))

def reduce : thick ⟶ graded thick := π ≫ classes

theorem reduce_quasi (x : Index) : QuasiIso (reduce.app x) := by
  haveI := quasi x
  haveI := classes_quasi x
  exact quasiIso_comp (π.app x) (classes.app x)

end Signed

end GLCFoundations.LiftWindow
