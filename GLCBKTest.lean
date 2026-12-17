import GLCBKTrack

/-! # A nondegenerate track in the actual end for the unbounded rational line -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension

namespace Rational
open FieldStages.Rational (U)
open Outgoing.Rational (edge nondegenerate outside)

abbrev vertex := sample U U edge
abbrev path := track U U edge

theorem larger (j : vectors U) : ∃ a : node U j, a.left.unop ≠ {j} := by
  obtain ⟨l,hl⟩ := outside {j}
  let r := insert l ({j} : Finset (vectors U))
  let f : ({j} : Finset (vectors U)) ⟶ r := homOfLE (Finset.subset_insert _ _)
  refine ⟨Over.mk f.op,?_⟩
  change r ≠ {j}
  intro e
  exact hl (e ▸ (show l ∈ r from Finset.mem_insert_self _ _))

theorem all_edges (j : vectors U) :
    ∃ a : node U j, a.left.unop ≠ {j} ∧
      (probe U U j a).app (op ⦋1⦌) path = edge j ∧
      ¬ ∃ z, (coord U U j).σ 0 z = (probe U U j a).app (op ⦋1⦌) path := by
  obtain ⟨a,h⟩ := larger j
  have e := track_probe U U edge j a h
  refine ⟨a,h,e,?_⟩
  rw [path,e]
  exact nondegenerate j

theorem moving : ¬ ∃ y, (total U U).σ 0 y = path := by
  obtain ⟨j,_⟩ := outside ∅
  obtain ⟨a,_,_,h⟩ := all_edges j
  rintro ⟨y,e⟩
  apply h
  refine ⟨(probe U U j a).app (op ⦋0⦌) y,?_⟩
  rw [← e]
  exact (FunctorToTypes.naturality _ _ (probe U U j a) (SimplexCategory.σ 0).op y).symm

theorem outside_image : ¬ ∃ x, (forward U U).app (op ⦋0⦌) x = vertex := by
  rintro ⟨x,h⟩
  apply moving
  refine ⟨vertex,?_⟩
  let τ : time.{0} (op ⦋1⦌) := ULift.up (𝟙 ⦋1⦌)
  change (total U U).σ 0 vertex = move U U ((total U U).σ 0 vertex) τ
  rw [← h]
  have e : (total U U).σ 0 ((forward U U).app (op ⦋0⦌) x) =
      (forward U U).app (op ⦋1⦌) ((whole U U).σ 0 x) :=
    (FunctorToTypes.naturality _ _ (forward U U) (SimplexCategory.σ 0).op x).symm
  rw [e,relative]

end Rational
end GLCFoundations.FieldStages.BK
