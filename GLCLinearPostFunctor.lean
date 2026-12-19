import GLCLinearPostAction
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A B D E : Ch k)

theorem act_id : eId SSet B ≫ act A B B = name (𝟙 (M A B)) := by
  haveI : Mono (realize (M A B) (M A B)) :=
    (NatTrans.mono_iff_mono_app _).mpr (fun t => (mono_iff_injective _).mpr (realize_injective _ _ t))
  apply (cancel_mono (realize (M A B) (M A B))).mp
  rw [assoc,act_realize,realize_id]
  exact Spaces.action_id A B

theorem act_comp : sHomComp B D E ≫ act A B E =
    (act A B D ⊗ act A D E) ≫ composition (M A B) (M A D) (M A E) := by
  haveI : Mono (realize (M A B) (M A E)) :=
    (NatTrans.mono_iff_mono_app _).mpr (fun t => (mono_iff_injective _).mpr (realize_injective _ _ t))
  apply (cancel_mono (realize (M A B) (M A E))).mp
  rw [assoc,act_realize,assoc,realize_comp,← assoc, ← tensor_comp,
    act_realize,act_realize]
  exact Spaces.action_comp A B D E

/-- The enriched representable with values in actual simplicial modules. -/
def represent : EnrichedFunctor SSet (Ch k) (Obj k) where
  obj := M A
  map := act A
  map_id := act_id A
  map_comp := act_comp A

theorem represent_forget :
    EnrichedFunctor.comp SSet (represent A) (forgetLinear k) = Spaces.fromSource A := by
  apply EnrichedFunctor.ext SSet (fun _ => rfl)
  intro X Y
  change (act A X Y ≫ realize (M A X) (M A Y)) ≫ 𝟙 _ = _
  rw [comp_id,act_realize]
  rfl

abbrev toModules : ambient k ⟶ nerve k := Spaces.onNerve (represent A)

theorem forget_eq : toModules A ≫ toKan k = Spaces.toSpaces A := by
  change Spaces.onNerve (EnrichedFunctor.comp SSet (represent A) (forgetLinear k)) = _
  rw [represent_forget]

open CoherentNerve
variable {B D}

theorem arrow_eq (f : B ⟶ D) :
    arrow ((toModules A).app _ (edge f)) = FiberCone.push k A f := by
  change decode (mappingUnitEquiv k B D f ≫ act A B D) = _
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (apply_act A B D ((mappingUnitEquiv k B D f).app t PUnit.unit) x).trans
    (congrFun (NatTrans.congr_app (FiberCone.postcomposition k A f) t) x)

theorem edge_eq (f : B ⟶ D) :
    (toModules A).app _ (edge f) = edge (FiberCone.push k A f) :=
  (edge_arrow _).symm.trans (congrArg edge (arrow_eq A f))

end GLCFoundations.LinearPost
