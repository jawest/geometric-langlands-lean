import GLCLegsTriangle
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] (B : Ch k)

theorem post_one : Spaces.post B (𝟙 B) = 𝟙 _ := by
  apply edge_injective
  rw [← Spaces.edge_post,ConeRotation.identity_edge,ConeRotation.identity_edge]
  refine (congrFun ((Spaces.toSpaces B).naturality (SimplexCategory.σ (0 : Fin 1)).op) (CoherentNerve.vertex B)).trans ?_
  apply congrArg (Spaces.nerve.σ 0)
  exact simplicialNerveVertices.injective rfl

/-- A triangle over the identity leg forces the candidate endomorphism
to be chain homotopic to the identity, by evaluation at the identity. -/
theorem terminal_test (f : B ⟶ B) (z : Spaces.nerve.{u} _⦋2⦌)
    (a : Spaces.nerve.δ 2 z = (Spaces.toSpaces B).app _ (edge (𝟙 B)))
    (b : Spaces.nerve.δ 0 z = (Spaces.toSpaces B).app _ (edge f))
    (c : Spaces.nerve.δ 1 z = (Spaces.toSpaces B).app _ (edge (𝟙 B))) :
    Nonempty (Homotopy (𝟙 B) f) := by
  rw [Spaces.edge_post] at a b c
  have p := relation (Spaces.post B (𝟙 B)) (Spaces.post B f) (Spaces.post B (𝟙 B)) z a b c
  apply detected
  rw [post_one,id_comp] at p
  rw [post_one]
  exact p

namespace Rational
open FieldStages.Weights.Telescope.Idem
open FieldStages.Weights.Telescope.Idem.Rational (cube projection idempotent)
open HomologicalComplex

theorem lost : ¬ Nonempty (Homotopy (𝟙 cube) projection) := by
  rintro ⟨h⟩
  apply Test.different
  rw [Test.P.map_id]
  exact congrArg (fun g => ModuleCat.Hom.hom g Test.lost) (h.homologyMap_eq 0)

end Rational

end GLCFoundations.FilteredField.Legs
