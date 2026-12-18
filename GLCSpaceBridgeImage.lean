import GLCSpaceBridgeTransport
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

open SimplicialModule
variable (A)

def bundle (k : Type u) [Field k] : SimplicialObject (ModuleCat.{u} k) ⥤ Kan.{u} where
  obj B := ⟨underlying B,kan B⟩
  map f := underlyingMap f
  map_id B := (forgetToSSet k).map_id B
  map_comp f g := (forgetToSSet k).map_comp f g

abbrev representable : Ch k ⥤ Kan.{u} := maps A ⋙ bundle k

theorem on_word (x : ComposableArrows (Ch k) n) :
    (Spaces.toSpaces A).app _ (strict x) = strict (x ⋙ representable A) := by
  refine Right.nerve_ext (n := n) (fun _ => rfl) ?_
  intro i j t v
  let f := x.map (homOfLE (show i.down ≤ j.down from SimplicialThickening.Path.le
      (J := CoherentNerve.Corner.V _) (i := i) (j := j) (v.obj 0)))
  change (eHomEquiv SSet f ≫ Spaces.action A _ _).app t PUnit.unit =
    (eHomEquiv SSet (Spaces.post A f)).app t PUnit.unit
  rw [Spaces.Subsets.action_post]

variable (D)

theorem imageDiagram : nerveDiagram D ≫ Spaces.toSpaces A = diagram (D ⋙ representable A) := by
  apply NatTrans.ext
  funext t a
  exact on_word A (a.down ⋙ D)

abbrev actual := Spaces.applyCone (Spaces.toSpaces A) (canonical D)
abbrev image := (representable A).mapCocone (colimit.cocone D)

theorem imageCone : Spaces.Subsets.asDiagram (imageDiagram A D) (actual A D) =
    coneOf (image A D) := by
  apply ConeData.ext
  · exact simplicialNerveVertices.injective rfl
  apply NatTrans.ext
  funext t a
  let x := patch (colimit.cocone D) (n := t.unop.len) a.down
  change (Spaces.toSpaces A).app _ ((ambient k).map (Transfer.single _).op (strict x.word)) = _
  rw [FunctorToTypes.naturality,on_word,sent_word]
  rfl

end GLCFoundations.FilteredField.SpaceBridge
