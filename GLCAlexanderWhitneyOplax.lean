import GLCAlexanderWhitneyUnit
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Normalization as an oplax monoidal functor

Open the scope `GLCFoundations.AlexanderWhitney` to use the pointwise and
chain tensor structures with Mathlib's `Functor.OplaxMonoidal` API.
The cotensorator goes from normalization of the pointwise tensor to the
total tensor of the two normalizations. The counit goes from normalization
of the constant unit to the chain unit.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

variable {R : Type u} [CommRing R]

section
-- Supply the curried tensor instances locally, as for the total associator.
local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

open Limits

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).obj A) :=
  inferInstanceAs (PreservesColimitsOfSize.{0,0} (tensorLeft A))

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).flip.obj A) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

variable (R)

/-- The tensor structure of Mathlib's total complex, for modules. -/
scoped instance chainMonoidal : MonoidalCategory (ChainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.monoidalCategory _ _

end

variable (R)

/-- The pointwise tensor structure on the underlying functor category. -/
scoped instance simplicialMonoidal : MonoidalCategory (SimplicialObject (ModuleCat.{u} R)) :=
  inferInstanceAs (MonoidalCategory (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R))

-- Mathlib states the unit axioms using inverse unitors. Our chain laws
-- use the forward maps, so cancel the target unitor once for both sides.
private theorem inverse_unitor {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A X : C} {B : D} (s : A ≅ X) (t : B ≅ F.obj X) (f : F.obj A ⟶ B)
    (h : f ≫ t.hom = F.map s.hom) : t.inv = F.map s.inv ≫ f := by
  rw [← cancel_mono t.hom, Iso.inv_hom_id, Category.assoc, h, ← F.map_comp,
    Iso.inv_hom_id, F.map_id]

/-- Alexander–Whitney gives Mathlib's normalized Moore functor an oplax
monoidal structure. Open the namespace scope to enable the instance. -/
scoped instance normalizationOplax :
    (normalizedMooreComplex (ModuleCat.{u} R)).OplaxMonoidal where
  η' := (unitIso R).hom
  δ' X Y := chainMap X Y
  δ'_natural_left {X Y} f Z := by
    have h := (chainMap_naturality X Z f (𝟙 Z)).symm
    rw [(normalizedMooreComplex _).map_id] at h
    rw [← tensorHom_id, ← tensorHom_id]
    exact h
  δ'_natural_right {X Y} Z f := by
    have h := (chainMap_naturality Z X (𝟙 Z) f).symm
    rw [(normalizedMooreComplex _).map_id] at h
    rw [← id_tensorHom, ← id_tensorHom]
    exact h
  oplax_associativity' X Y Z := chainMap_assoc X Y Z
  oplax_left_unitality' X := by
    refine inverse_unitor (normalizedMooreComplex _) (pointwiseLeft X)
      (totalLeft (chains X)) (chainMap (pointwiseUnit R) X ≫
        totalTensorMap (unitIso R).hom (𝟙 (chains X))) ?_
    rw [Category.assoc]
    exact chainMap_leftUnit X
  oplax_right_unitality' X := by
    refine inverse_unitor (normalizedMooreComplex _) (pointwiseRight X)
      (totalRight (chains X)) (chainMap X (pointwiseUnit R) ≫
        totalTensorMap (𝟙 (chains X)) (unitIso R).hom) ?_
    rw [Category.assoc]
    exact chainMap_rightUnit X

open Functor.OplaxMonoidal

theorem normalization_η :
    η (normalizedMooreComplex (ModuleCat.{u} R)) = (unitIso R).hom := rfl

/-- The oplax counit identifies the two units isomorphically. -/
scoped instance normalization_η_isIso :
    IsIso (η (normalizedMooreComplex (ModuleCat.{u} R))) :=
  inferInstanceAs (IsIso (unitIso R).hom)

variable {R} (X Y : SimplicialObject (ModuleCat.{u} R))

theorem normalization_δ :
    δ (normalizedMooreComplex (ModuleCat R)) X Y = chainMap X Y := rfl

/-- Every bidegree of the packaged cotensorator is the original cut. -/
theorem normalization_δ_coordinate {p q n : ℕ} (h : p + q = n) :
    (δ (normalizedMooreComplex (ModuleCat R)) X Y).f n ≫
      coordinate (chains X) (chains Y) h = normalizedCut X Y h :=
  chainMap_coordinate X Y h

end GLCFoundations.AlexanderWhitney
