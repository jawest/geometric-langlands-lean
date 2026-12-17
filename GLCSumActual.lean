import GLCSumCenter
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)
variable (v : (full F) _⦋0⦌)

abbrev actual := Right.space (canonical F) v
abbrev simple := Cocones.out (one (total F)) (gatherAt F v)

def outIso : simple F v ≅ actual F v :=
  Reflection.mapsIso (sliceIso F) rfl (expand_gather F v)

def projection : actual F v ⟶ rightMaps k (targetAt F v) (total F) :=
  Reflection.onRight (targetMap F) (canonical_target F) (target_eq F v)

abbrev chosen := Cocones.center (one (total F)) (gatherAt F v) ≫ (outIso F v).hom
abbrev track := ((outIso F v).inv ▷ I) ≫
  Cocones.cylinder (one (total F)) (gatherAt F v) ≫ (outIso F v).hom

theorem chosen_projection :
    (chosen F v ≫ projection F v).app (op ⦋0⦌) PUnit.unit = joint F v := by
  apply Subtype.ext
  exact center_tip (one (total F)) (gatherAt F v)

theorem track_start :
    endpoint _ 0 ≫ track F v = ChosenFiniteProducts.toUnit _ ≫ chosen F v := by
  apply NatTrans.ext
  funext t x
  exact congrArg ((outIso F v).hom.app t) (move_zero (d := one (total F)) (y := gatherAt F v)
    (n := t.unop.len) ((outIso F v).inv.app t x))

theorem track_end : endpoint _ 1 ≫ track F v = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  exact (congrArg ((outIso F v).hom.app t) (move_one (d := one (total F)) (y := gatherAt F v)
    (n := t.unop.len) ((outIso F v).inv.app t x))).trans
    (congrFun (NatTrans.congr_app (outIso F v).inv_hom_id t) x)

theorem track_chosen : (chosen F v ▷ I) ≫ track F v = hold _ ≫ chosen F v := by
  rw [track,chosen,← Category.assoc,← comp_whiskerRight,Category.assoc (Cocones.center _ _),
    Iso.hom_inv_id,Category.comp_id]
  apply NatTrans.ext
  funext t x
  exact congrArg ((outIso F v).hom.app t) (fixed_center (one (total F)) (gatherAt F v)
    (n := t.unop.len) x.2.down)

theorem actual_contractible : Reflection.contracts (actual F v) :=
  ⟨chosen F v,track F v,track_start F v,track_end F v⟩

end GLCFoundations.FieldStages.Weights.Sums
