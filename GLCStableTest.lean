import GLCStableCriterion
import GLCSquareTotalTest

/-! # A nondegenerate loop in both finite mapping comparisons -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.StableSquare
open CoherentNerve CoherentNerve.Right CoherentNerve.Span.Under CoherentNerve.Reflection
open SimplicialModule
open ConeTrack (rightMaps rightIso rightRestrict)

namespace Rational
open Square.Rational
open FiberCone.Cospan (line z)
open HomologicalComplex CochainComplex
local notation "K" => SquareTotal.Ch ℚ
local instance : SimplicialCategory K := mappingSimplicialCategory ℚ
local instance : HasFiniteBiproducts K := HasFiniteBiproducts.of_hasFiniteProducts
abbrev R := rightMaps ℚ C line

def loop : R _⦋1⦌ := (toRight line C).app (op ⦋1⦌) (ULift.up (path 1))

theorem loop_faces : R.δ 0 loop = R.δ 1 loop := by
  unfold loop
  change (Right.hom line C).map (SimplexCategory.δ 0).op _ =
    (Right.hom line C).map (SimplexCategory.δ 1).op _
  rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality]
  apply congrArg
  apply ULift.ext
  change (sHom line C).δ 0 (path 1) = (sHom line C).δ 1 (path 1)
  rw [path_end,path_start,show z ≫ mappingCone.inr z = 0 from zero_comp]

theorem loop_nondegenerate (a : R _⦋0⦌) : loop ≠ R.σ 0 a := by
  intro h
  have e : R.δ 0 loop = a := by
    rw [h]
    exact congrFun (R.δ_comp_σ_self (i := (0 : Fin 1))) a
  rw [← e] at h
  change (toRight line C).app (op ⦋1⦌) (ULift.up (path 1)) =
    (Right.hom line C).map (SimplexCategory.σ 0).op
      ((Right.hom line C).map (SimplexCategory.δ 0).op
        ((toRight line C).app _ (ULift.up (path 1)))) at h
  rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality] at h
  have d := congrArg ULift.down (toRight_injective (X := line) (Y := C) _ h)
  change path 1 = ((mappingModule ℚ line C).σ 0).hom _ at d
  have b := coefficient_eq 1
  unfold coefficient at b
  dsimp only at b
  rw [actual_eq,d,simplexRead_degenerate] at b
  simp at b

def pair (T : K) : Bool → K
  | false => 0
  | true => T

def prodEdge : ∀ j, (rightMaps ℚ (pair C j) line) _⦋1⦌
  | false => (toRight line (0 : K)).app (op ⦋1⦌)
      (ULift.up (0 : (mappingModule ℚ line (0 : K)) _⦋1⦌))
  | true => loop

def coprodEdge : ∀ j, (rightMaps ℚ C (pair line j)) _⦋1⦌
  | false => (toRight (0 : K) C).app (op ⦋1⦌)
      (ULift.up (0 : (mappingModule ℚ (0 : K) C) _⦋1⦌))
  | true => loop

theorem detected {S : SSet.{1}} (p : S ⟶ R) (x : S _⦋1⦌) (h : p.app _ x = loop) :
    ∀ a : S _⦋0⦌, x ≠ S.σ 0 a := by
  intro a e
  apply loop_nondegenerate (p.app _ a)
  rw [← h,e]
  exact FunctorToTypes.naturality _ _ p (SimplexCategory.σ 0).op a

theorem product_test :
    ∃ x : (rightMaps ℚ (⨁ pair C) line) _⦋1⦌,
      (∀ j, (FiberCone.rightPush ℚ line (biproduct.π (pair C) j)).app _ x = prodEdge j) ∧
      ∀ a, x ≠ (rightMaps ℚ (⨁ pair C) line).σ 0 a := by
  obtain ⟨x,h⟩ := (Product.right ℚ line (pair C) (op ⦋1⦌)).2 prodEdge
  exact ⟨x,congrFun h,detected (FiberCone.rightPush ℚ line
    (biproduct.π (pair C) true)) x (congrFun h true)⟩

theorem coproduct_test :
    ∃ x : (rightMaps ℚ C (⨁ pair line)) _⦋1⦌,
      (∀ j, (rightRestrict ℚ C (biproduct.ι (pair line) j)).app _ x = coprodEdge j) ∧
      ∀ a, x ≠ (rightMaps ℚ C (⨁ pair line)).σ 0 a := by
  obtain ⟨x,h⟩ := (Coproduct.right ℚ C (pair line) (op ⦋1⦌)).2 coprodEdge
  exact ⟨x,congrFun h,detected (rightRestrict ℚ C
    (biproduct.ι (pair line) true)) x (congrFun h true)⟩

end Rational
end GLCFoundations.StableSquare
