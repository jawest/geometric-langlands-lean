import GLCAffineCartierDetection

/-!
# Sheaves with an explicit operator target

Morphisms are pairs of module-sheaf maps commuting with the additive
operator on every open. This ambient category retains the form target
as data, with no intrinsic differential-sheaf identification.
-/

open CategoryTheory Opposite AlgebraicGeometry
namespace GLCAffineCartier.Descent
open Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

structure OperatorSheaf (Z : Scheme.{u}) where
  source : Z.Modules
  target : Z.Modules
  op : ∀ U, Sec source U →+ Sec target U
  res : ∀ {U V : Z.Opens} (i : V ⟶ U) (x : Sec source U),
    op V (source.val.map i.op x) = target.val.map i.op (op U x)

variable {Z : Scheme.{u}}

@[ext] structure OperatorMap (P Q : OperatorSheaf Z) where
  base : P.source ⟶ Q.source
  form : P.target ⟶ Q.target
  horizontal : Commutes P.op Q.op base form

instance operatorCategory : Category (OperatorSheaf Z) where
  Hom := OperatorMap
  id _ := ⟨𝟙 _, 𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.base ≫ g.base, f.form ≫ g.form, fun U x =>
    (congrArg (g.form.val.app (op U)) (f.horizontal U x)).trans (g.horizontal U _)⟩
  id_comp _ := OperatorMap.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := OperatorMap.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := OperatorMap.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

def sourceFunctor (Z : Scheme.{u}) : OperatorSheaf Z ⥤ Z.Modules where
  obj P := P.source
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

def targetFunctor (Z : Scheme.{u}) : OperatorSheaf Z ⥤ Z.Modules where
  obj P := P.target
  map f := f.form
  map_id _ := rfl
  map_comp _ _ := rfl

end
end GLCAffineCartier.Descent
