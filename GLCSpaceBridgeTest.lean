import GLCSpaceBridgeLoop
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

namespace Example
open FieldStages.Weights.Telescope.Compact (push encode encode_push encode_zero)
open Test (P)
open Rational (cube)
open Moore

attribute [local instance] Test.filtered

abbrev M := (maps source).obj cube
abbrev onArrow (f : Shape.star ⟶ Shape.star) :=
  mapBasedEdge M ((maps source).map (P.map f))
abbrev toTotal := mapBasedEdge M ((maps source).map (leg P .star))
abbrev intoPlain := mapBasedEdge M (colimit.ι (spaces P source) .star)

theorem equalized (x : basedEdges M) :
    onArrow e (onArrow (𝟙 _) x) = onArrow e (onArrow e x) := by
  have r : (maps source).map (P.map (𝟙 Shape.star)) ≫ (maps source).map (P.map e) =
      (maps source).map (P.map e) ≫ (maps source).map (P.map e) := by
    rw [← (maps source).map_comp,← (maps source).map_comp,← P.map_comp,← P.map_comp];rfl
  exact Subtype.ext (congrArg (fun f => ModuleCat.Hom.hom (NatTrans.app f (op ⦋1⦌)) x.val) r)

theorem after (x : basedEdges M) :
    mapBasedEdge _ (comparisonMap P source) (intoPlain x) = toTotal x := by
  have w : colimit.ι (spaces P source) .star ≫ comparisonMap P source = (maps source).map (leg P .star) :=
    colimit.ι_desc ((maps source).mapCocone (colimit.cocone P)) _
  exact Subtype.ext (congrArg (fun f => ModuleCat.Hom.hom (NatTrans.app f (op ⦋1⦌)) x.val) w)

theorem regression :
    e ≠ 𝟙 Shape.star ∧ IsColimitVertex (nerveDiagram P) (canonical P) ∧
    Cylinder.Witness Spaces.nerve (edge (forward source P)) ∧
    ∃ x : basedEdges M,
      ¬ Based (onArrow (𝟙 _) x) (onArrow e x) ∧
      onArrow e (onArrow (𝟙 _) x) = onArrow e (onArrow e x) ∧
      mapBasedEdge _ (comparisonMap P source) (intoPlain x) = toTotal x ∧
      ¬ Based (toTotal x) 0 := by
  obtain ⟨x,h⟩ := edgeClass_surjective M loop
  refine ⟨distinct,Windows.coherent_colimit P,tip_witness P good,x,?_,equalized x,after x,?_⟩
  · intro b
    have u := square_invariant b
    unfold onArrow at u
    rw [← edgeClass_naturality,← edgeClass_naturality,h] at u
    exact different u
  intro b
  have u := square_invariant b
  unfold toTotal at u
  rw [← edgeClass_naturality,h,map_zero] at u
  exact survives u

end Example

end GLCFoundations.FilteredField.SpaceBridge
