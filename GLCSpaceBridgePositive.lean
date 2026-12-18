import GLCSpaceBridgeWindow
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
local notation "Q" => HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)
attribute [local instance] Test.filtered

abbrev source := cube⟦(-1 : ℤ)⟧
theorem good : PerfectNerve.Good source := PerfectNerve.shifted Projector.Example.cube_good _

def cancel : ((Q).obj source)⟦(1 : ℤ)⟧ ≅ (Q).obj cube :=
  (((Q).commShiftIso (1 : ℤ)).app source).symm ≪≫
    ((Q).mapIso ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel _)).app cube))

def loop : mappingHomology ℚ 1 source cube := (encode 1 source cube).symm cancel.hom

theorem detects {T : Ch ℚ} {f g : cube ⟶ T}
    (h : (push 1 source f).hom loop = (push 1 source g).hom loop) :
    homologyMap f 0 = homologyMap g 0 := by
  have r := congrArg (encode 1 source T) h
  rw [encode_push,encode_push,loop,Equiv.apply_symm_apply] at r
  have e : (Q).map f = (Q).map g := (cancel_epi cancel.hom).mp r
  exact (HomotopyCategory.homotopyOfEq f g e).homologyMap_eq 0

theorem different : (push 1 source (P.map (𝟙 Shape.star))).hom loop ≠
    (push 1 source (P.map e)).hom loop := by
  intro h
  exact Test.different (congrArg (fun g => ModuleCat.Hom.hom g Test.lost) (detects h))

theorem survives : (push 1 source (leg P .star)).hom loop ≠ 0 := by
  intro h
  have z : (push 1 source (leg P .star)).hom loop =
      (push 1 source (0 : cube ⟶ point P)).hom loop := by
    rw [h,FieldStages.Weights.Telescope.Compact.push_zero]
  have w := detects z
  rw [homologyMap_zero] at w
  exact Test.survives (congrArg (fun g => ModuleCat.Hom.hom g Test.kept) w)

end Example

end GLCFoundations.FilteredField.SpaceBridge
