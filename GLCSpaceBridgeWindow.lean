import GLCSpaceBridgePrism
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open Spaces.Straight (Hom)
variable [IsFiltered J] (D)

/-- Use one stage simultaneously for the prescribed objects, the
parallel-arrow relations and a finite simplicial test of the mapped apex. -/
theorem common {K : SSet.{u}} (a : PerfectNerve.Good A) (fin : Finite (Cell K))
    (f : K ⟶ total D A) (O : Finset J) (R : Finset (Ar J)) :
    ∃ j, ∃ c : EndCap (window O R).ι, c.top = vertex j ∧
      ∃ g : K ⟶ atStage D A j, Hom f (g ≫ includeAt D A j) := by
  obtain ⟨i,x,h⟩ := factor_space D a fin f
  obtain ⟨j,g,t⟩ := to_common (insert i O) R
  let w (i : J) (h : i ∈ O) := g i (Finset.mem_insert_of_mem h)
  let p {n : ℕ} (x : (window O R : SSet) _⦋n⦌) : Patch J n :=
    ⟨x.val.down,j,fun l => w _ (x.property.1 l),
      fun l m f => t _ _ _ _ _ (x.property.2 l m f)⟩
  let c : EndCap (window O R).ι := {
    top := vertex j
    add := fun x => ULift.up (p x).word
    head := fun x => ULift.ext _ _ (p x).first
    tail := fun x => ULift.ext _ _ (p x).tip_eq
    pull := fun f x => ULift.ext _ _ ((p x).pull_word f) }
  let b := g i (Finset.mem_insert_self _ _)
  have r : step D A b ≫ includeAt D A j = includeAt D A i := (image A D).w b
  exact ⟨j,c,rfl,x ≫ step D A b,by rw [assoc,r];exact h⟩

abbrev displayed (A : Ch k) := nerveDiagram D ≫ Spaces.toSpaces A

omit [IsFiltered J] in
theorem image_leg (A : Ch k) (i : J) :
    (actual A D).cells.app _ (vertex i) = edge ((image A D).ι.app i) := by
  change (Spaces.toSpaces A).app (op ⦋1⦌) ((canonical D).cells.app _ (vertex i)) = _
  rw [legs,Spaces.edge_post]
  rfl

/-- The leading edge of the prism is exactly the canonical inclusion
of the chosen stage. The whole restriction to the window, on every
coherent target and all higher simplices, lifts to the indicated slice. -/
theorem window_lift {K : SSet.{u}} (a : PerfectNerve.Good A) (fin : Finite (Cell K))
    (f : K ⟶ total D A) (O : Finset J) (R : Finset (Ar J)) :
    ∃ j, ∃ c : EndCap (window O R).ι,
    (∃ g : K ⟶ atStage D A j, Hom f (g ≫ includeAt D A j)) ∧
    (prepend c (actual A D)).tip = edge ((image A D).ι.app j) ∧
    lift c (displayed D A) ≫ Cylinder.out _ = Cocones.restrict _ rfl := by
  obtain ⟨j,c,t,h⟩ := common D a fin f O R
  refine ⟨j,c,h,?_,lift_out c _⟩
  change (actual A D).cells.app _ c.top = _
  rw [t,image_leg]

end GLCFoundations.FilteredField.SpaceBridge
