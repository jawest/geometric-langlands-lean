import GLCJoinLiftDouble

/-! # Parallel arrows from zero and a contrasting pair of coherent triangles -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}


open SimplicialCategory Corner
open scoped ZeroObject
namespace Parallel
open Square.Rational
open FiberCone.Cospan (line)
local notation "K" => SquareTotal.Ch ℚ
local instance : SimplicialCategory K := mappingSimplicialCategory ℚ
local instance : SSet.Quasicategory N := mappingNerve_quasicategory ℚ

def arrowDiagram : (Δ[1] : SSet.{1}) ⟶ N :=
  SSet.yonedaEquiv.symm (edge (0 : (0 : K) ⟶ line))

theorem forced : Rigid arrowDiagram := by
  apply rigid_of_first (C := K) (p := 0)
  have h : SSet.yonedaEquiv arrowDiagram = edge (0 : (0 : K) ⟶ line) :=
    Equiv.apply_symm_apply _ _
  have obj : (SSet.yonedaEquiv arrowDiagram).obj (pt (first _)) = (0 : K) := by
    rw [h]; rfl
  erw [obj]
  intro T t
  change Subsingleton ((mappingModule ℚ (0 : K) T).obj t)
  exact ⟨fun x y => (StableSquare.from_zero ℚ T (isZero_zero _) t x).trans
    (StableSquare.from_zero ℚ T (isZero_zero _) t y).symm⟩

theorem nonconstant : SSet.yonedaEquiv arrowDiagram ∈ N.nonDegenerate 1 := by
  intro e
  rw [SSet.degenerate_eq_iUnion_range_σ] at e
  obtain ⟨j,⟨v,h⟩⟩ := Set.mem_iUnion.mp e
  have eq : (SSet.yonedaEquiv arrowDiagram).obj (pt (first _)) =
      (SSet.yonedaEquiv arrowDiagram).obj (pt (last _)) := by
    rw [← h]; fin_cases j; rfl
  rw [arrowDiagram,Equiv.apply_symm_apply] at eq
  change (0 : K) = line at eq
  have b := coefficient_eq 1
  unfold coefficient at b
  dsimp only at b
  rw [StableSquare.from_zero ℚ C (eq ▸ isZero_zero _) _ (actualPath 1)] at b
  simp at b

theorem parallel_colimit :
    IsColimitVertex (duplicate arrowDiagram) (glued arrowDiagram) ∧
      (target (duplicate arrowDiagram)).app _ (glued arrowDiagram) = Right.point line := by
  refine ⟨double_colimit _ forced,?_⟩
  change (target arrowDiagram).app _ (lastCone arrowDiagram) = _
  rw [lastCone_vertex,arrowDiagram,Equiv.apply_symm_apply]
  apply (simplicialNerveVertices (C := K)).injective
  rfl

open Rational (doubleDiagram left_triangle right_triangle triangleDiagram flat)

theorem incompatible_choices : SSet.Quasicategory (under doubleDiagram) ∧
    ¬ ∃ x : (under doubleDiagram) _⦋0⦌,
      (restrict _ left_triangle).app _ x = lastCone triangleDiagram ∧
      (restrict _ right_triangle).app _ x = lastCone flat := by
  letI : SSet.Quasicategory
      (under (Limits.pushout.inl Rational.rim Rational.rim ≫ doubleDiagram)) := simplex_quasi _
  exact ⟨attachment_quasi (IsPushout.of_hasPushout Rational.rim Rational.rim) _,
    fun ⟨x,l,r⟩ => Rational.incompatible x l r⟩

end Parallel
end GLCFoundations.CoherentNerve.Cocones.Lifting
