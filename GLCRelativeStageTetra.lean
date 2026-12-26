import GLCRelativeStageSigns
import GLCRightRetraction
import GLCFiberRight

/-! An explicit nondegenerate right 2-simplex. Reading its successive
triangle faces via the checked retraction detects both signs. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

namespace Late
open SignedSpan.Rational (line)
open ConeTrack CochainComplex.HomComplex
abbrev M := mappingModule ℚ line T
abbrev R := rightMaps ℚ T line
def film : M _⦋2⦌ := (M.σ 0).hom late.path - (M.σ 1).hom late.path
def tetra : R _⦋2⦌ := (intoRight ℚ line T).app (op ⦋2⦌) (ULift.up film)

def score (x : R _⦋1⦌) : ℚ :=
  scalar (δ (-1) 0 ((simplexRead ℚ line T 1).hom
    ((fromRight ℚ line T).app (op ⦋1⦌) x).down))

theorem observe (i : Fin 3) :
    score (R.δ i tetra) =
    scalar (δ (-1) 0 ((simplexRead ℚ line T 1).hom ((M.δ i).hom film))) := by
  have a : ((fromRight ℚ line T).app (op ⦋1⦌) (R.δ i tetra)).down = (M.δ i).hom film := by
    have e := congrFun ((fromRight ℚ line T).naturality (SimplexCategory.δ i).op) tetra
    change (fromRight ℚ line T).app _ (R.δ i tetra) =
      (enrichedMaps ℚ line T).δ i ((fromRight ℚ line T).app _ tetra) at e
    rw [show (fromRight ℚ line T).app _ tetra = ULift.up film from
      intoRight_apply ℚ line T 2 _] at e
    exact congrArg ULift.down e
  unfold score
  rw [a]

theorem signedFaces :
    score (R.δ 0 tetra) = -1 ∧ score (R.δ 1 tetra) = 0 ∧ score (R.δ 2 tetra) = 1 := by
  let e := late.path
  have u : (M.δ 0).hom ((M.σ 0).hom e) = e :=
    congrArg (fun m => ModuleCat.Hom.hom m e) (M.δ_comp_σ_self (i:=(0 : Fin 2)))
  have v : (M.δ 0).hom ((M.σ 1).hom e) = (M.σ 0).hom ((M.δ 0).hom e) :=
    congrArg (fun m => ModuleCat.Hom.hom m e)
      (M.δ_comp_σ_of_le (i:=(0 : Fin 2)) (j:=(0 : Fin 1)) (by decide))
  have w : (M.δ 1).hom ((M.σ 0).hom e) = e :=
    congrArg (fun m => ModuleCat.Hom.hom m e) (M.δ_comp_σ_succ (i:=(0 : Fin 2)))
  have x : (M.δ 1).hom ((M.σ 1).hom e) = e :=
    congrArg (fun m => ModuleCat.Hom.hom m e) (M.δ_comp_σ_self (i:=(1 : Fin 2)))
  have y : (M.δ 2).hom ((M.σ 0).hom e) = (M.σ 0).hom ((M.δ 1).hom e) :=
    congrArg (fun m => ModuleCat.Hom.hom m e)
      (M.δ_comp_σ_of_gt (i:=(1 : Fin 2)) (j:=(0 : Fin 1)) (by decide))
  have z : (M.δ 2).hom ((M.σ 1).hom e) = e :=
    congrArg (fun m => ModuleCat.Hom.hom m e) (M.δ_comp_σ_succ (i:=(1 : Fin 2)))
  refine ⟨?_,?_,?_⟩
  · rw [observe,film,map_sub,u,v,map_sub,simplexRead_degenerate,sub_zero]
    exact signed late
  · rw [observe,film,map_sub,w,x,sub_self,map_zero,δ_zero]
    simp [scalar]
  · rw [observe,film,map_sub,y,z,map_sub,simplexRead_degenerate,zero_sub]
    exact oriented.1

theorem genuine : ∀ j : Fin 2, ∀ x : R _⦋1⦌, R.σ j x ≠ tetra := by
  intro j x h
  have a := congrFun (R.δ_comp_σ_self (i:=j)) x
  have b := congrFun (R.δ_comp_σ_succ (i:=j)) x
  change R.δ j.castSucc (R.σ j x) = x at a
  change R.δ j.succ (R.σ j x) = x at b
  rw [h] at a b
  have t := congrArg score (a.trans b.symm)
  fin_cases j
  · change score (R.δ 0 tetra) = score (R.δ 1 tetra) at t
    rw [signedFaces.1,signedFaces.2.1] at t
    norm_num at t
  change score (R.δ 1 tetra) = score (R.δ 2 tetra) at t
  rw [signedFaces.2.1,signedFaces.2.2] at t
  norm_num at t

end Late

end GLCFoundations.FilteredField.RelativeStage
