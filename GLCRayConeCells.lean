import GLCRayConeIndex
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

namespace Example
open FilteredField
open Rungs.Example (marks token empty_edge distinct thin_triangles)
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open FiberCone.Cospan (line)
open Square.Rational (side)

def pt (a b : Fin 2) : Point := ULift.up (a,b)

def bits (x : Point) : Fin 2 × Fin 2 := (show ULift.{1} (Fin 2 × Fin 2) from x).down

def cell (r : ℕ) (i j : Fin 2) : sheet _⦋2⦌ :=
  (token r,show ComposableArrows Point 2 from {
    obj a := pt ((SimplexCategory.σ i).toOrderHom a) ((SimplexCategory.σ j).toOrderHom a)
    map f := homOfLE ⟨(SimplexCategory.σ i).toOrderHom.monotone (leOfHom f),
      (SimplexCategory.σ j).toOrderHom.monotone (leOfHom f)⟩
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ })

theorem genuine (r : ℕ) (h : r ≠ 0) (i j : Fin 2) :
    cell r i j ∈ sheet.nonDegenerate 2 := by
  intro e
  apply Rungs.Example.nondegenerate r h
  rw [sheet.degenerate_eq_iUnion_range_σ] at e
  rw [marks.degenerate_eq_iUnion_range_σ]
  obtain ⟨m,x,t⟩ := Set.mem_iUnion.mp e
  exact Set.mem_iUnion.mpr ⟨m,x.1,congrArg Prod.fst t⟩

theorem not_ordinary (C : Type 1) [SmallCategory C] :
    ¬ Nonempty (sheet ≅ CategoryTheory.nerve C) := by
  rintro ⟨p⟩
  have d (i : Fin 3) : (CategoryTheory.nerve C).δ i (p.hom.app _ (cell 1 1 0)) =
      (CategoryTheory.nerve C).δ i (p.hom.app _ (cell 2 1 0)) := by
    change (CategoryTheory.nerve C).map _ _ = (CategoryTheory.nerve C).map _ _
    rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality]
    exact congrArg (p.hom.app _) (Prod.ext ((empty_edge 1 i).trans (empty_edge 2 i).symm) rfl)
  exact distinct (congrArg Prod.fst ((mono_iff_injective (p.hom.app _)).mp inferInstance
    (thin_triangles (d 2) (d 0))))

def xbit {t : SimplexCategoryᵒᵖ} (z : square.obj t) : t.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => (bits (z.obj i)).1,
    fun _ _ h => (leOfHom (z.map (homOfLE h))).1⟩

def ybit {t : SimplexCategoryᵒᵖ} (z : square.obj t) : t.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => (bits (z.obj i)).2,
    fun _ _ h => (leOfHom (z.map (homOfLE h))).2⟩

def signed : sheet ⟶ ambient ℚ where
  app _ z := KanSquare.run (side 1) (side (-1)) (xbit z.2) (ybit z.2)
  naturality _ _ θ := funext fun z => KanSquare.run_naturality _ _ Capped.Grid.common
    (xbit z.2) (ybit z.2) θ.unop

theorem signs : signed.app _ (cell 1 1 0) = side 1 ∧ signed.app _ (cell 2 0 1) = side (-1) :=
  KanSquare.run_triangles _ _ Capped.Grid.common

end Example

end GLCFoundations.RayCone
