import GLCCoconeInitial
import GLCStableTest
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-! # The last cocone of a nondegenerate coherent rational triangle -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open SimplicialCategory ConeRotation

theorem degenerate_path {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (x : (SimplicialNerve C) _⦋2⦌) (h : x ∈ (SimplicialNerve C).degenerate 2) :
    ∃ a, trianglePath x = (sHom _ _).σ 0 a := by
  rw [SSet.degenerate_eq_iUnion_range_σ] at h
  obtain ⟨i,⟨e,rfl⟩⟩ := Set.mem_iUnion.mp h
  obtain ⟨D,hD⟩ : ∃ D : ComposableArrows C 2, (SimplicialNerve C).σ i e = strict D := by
    rw [← edge_arrow e]
    refine ⟨(nerve C).σ i (ComposableArrows.mk₁ (CoherentNerve.arrow e)),?_⟩
    exact (congrFun ((comparison C).naturality (SimplexCategory.σ i).op) _).symm
  rw [hD]
  let f := D.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
  exact ⟨homEquiv' _ _ f,(constant_degen f).symm⟩

namespace Rational
open Square.Rational FiberCone.Cospan
local notation "K" => SquareTotal.Ch ℚ
local instance : SimplicialCategory K := mappingSimplicialCategory ℚ

def triangleDiagram : (Δ[2] : SSet.{1}) ⟶ N := SSet.yonedaEquiv.symm (side 1)

theorem genuine : side 1 ∈ N.nonDegenerate 2 := by
  intro h
  obtain ⟨a,e⟩ := degenerate_path (C := K) (side 1) h
  change actualPath 1 = ((mappingModule ℚ line C).σ 0).hom a at e
  have b := coefficient_eq 1
  unfold coefficient at b
  dsimp only at b
  rw [e,simplexRead_degenerate] at b
  simp at b

theorem tip_is_cone :
    (target triangleDiagram).app _ (lastCone triangleDiagram) = Right.point C := by
  rw [lastCone_vertex,triangleDiagram,Equiv.apply_symm_apply]
  apply (simplicialNerveVertices (C := K)).injective
  rfl

theorem regression :
    IsColimitVertex triangleDiagram (lastCone triangleDiagram) ∧
    N.map (front 2 0).op (read (d := triangleDiagram) (n := 0) (lastCone triangleDiagram)) ∈
      N.nonDegenerate 2 ∧ coefficient 1 = 1 := by
  letI : SSet.Quasicategory N := mappingNerve_quasicategory ℚ
  refine ⟨simplex_colimit triangleDiagram,?_,coefficient_eq 1⟩
  rw [read_base,triangleDiagram,Equiv.apply_symm_apply]
  exact genuine

end Rational
end GLCFoundations.CoherentNerve.Cocones
