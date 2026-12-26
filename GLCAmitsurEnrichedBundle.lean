import GLCAmitsurIntrinsicWord
import Mathlib.CategoryTheory.Enriched.Basic

/-! Generalize the swap in GLCMappingSimplicialAssoc to dg models
over commutative rings. Mathlib takes the earlier arrow first. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurEnriched
open GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom


theorem eval_assoc {k : Type u} [CommRing k]
    {X Y Z P Q W : SimplicialObject (ModuleCat.{u} k)}
    (a : pointwise X Y ⟶ P) (b : pointwise P Z ⟶ W)
    (c : pointwise Y Z ⟶ Q) (d : pointwise X Q ⟶ W)
    (e : pointwiseMap _ _ a (𝟙 Z) ≫ b = (pointwiseAssoc X Y Z).hom ≫
      pointwiseMap _ _ (𝟙 X) c ≫ d)
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (z : Z _⦋n⦌) :
    (b.app (op ⦋n⦌)).hom ((a.app (op ⦋n⦌)).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (d.app (op ⦋n⦌)).hom (x ⊗ₜ[k] (c.app (op ⦋n⦌)).hom (y ⊗ₜ[k] z)) :=
  congrArg (fun m => ModuleCat.Hom.hom m ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) (NatTrans.congr_app e (op ⦋n⦌))

section Bundle
variable {k' : Type u} [CommRing k']
local instance : BraidedCategory (SimplicialObject (ModuleCat.{u} k')) :=
  inferInstanceAs (BraidedCategory (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} k'))

def flipPair {X Y Z : SimplicialObject (ModuleCat.{u} k')}
    (a : pointwise X Y ⟶ Z) : pointwise Y X ⟶ Z :=
  (β_ Y X).hom ≫ a

theorem flip_assoc {X Y Z P Q W : SimplicialObject (ModuleCat.{u} k')}
    (a : pointwise X Y ⟶ P) (b : pointwise P Z ⟶ W)
    (c : pointwise Y Z ⟶ Q) (d : pointwise X Q ⟶ W)
    (e : pointwiseMap _ _ a (𝟙 Z) ≫ b = (pointwiseAssoc X Y Z).hom ≫
      pointwiseMap _ _ (𝟙 X) c ≫ d) :
    (α_ Z Y X).inv ≫ flipPair c ▷ X ≫ flipPair d =
      Z ◁ flipPair a ≫ flipPair b := by
  rw [Iso.inv_comp_eq]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro z y x
  exact (eval_assoc a b c d e (n := t.unop.len) x y z).symm

theorem flip_left {X Y : SimplicialObject (ModuleCat.{u} k')}
    (i : pointwiseUnit k' ⟶ Y) (a : pointwise X Y ⟶ X)
    (e : pointwiseMap _ _ (𝟙 X) i ≫ a = (pointwiseRight X).hom) :
    (λ_ X).inv ≫ i ▷ X ≫ flipPair a = 𝟙 X := by
  rw [← cancel_epi (λ_ X).hom, Iso.hom_inv_id_assoc, Category.comp_id]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  exact congrArg (fun m => ModuleCat.Hom.hom m (x ⊗ₜ[k'] r)) (NatTrans.congr_app e t)

theorem flip_right {X Y : SimplicialObject (ModuleCat.{u} k')}
    (i : pointwiseUnit k' ⟶ Y) (a : pointwise Y X ⟶ X)
    (e : pointwiseMap _ _ i (𝟙 X) ≫ a = (pointwiseLeft X).hom) :
    (ρ_ X).inv ≫ X ◁ i ≫ flipPair a = 𝟙 X := by
  rw [← cancel_epi (ρ_ X).hom, Iso.hom_inv_id_assoc, Category.comp_id]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x r
  exact congrArg (fun m => ModuleCat.Hom.hom m (r ⊗ₜ[k'] x)) (NatTrans.congr_app e t)


variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X)

def enriched : EnrichedCategory (SimplicialObject (ModuleCat.{u} k)) X where
  Hom := space C
  id := simpId C
  comp E F G := flipPair (compose C E F G)
  id_comp E F := flip_left _ _ (compose_rightId C E F)
  comp_id E F := flip_right _ _ (compose_leftId C E F)
  assoc E F G H := flip_assoc _ _ _ _ (compose_assoc C E F G H)

end Bundle

end GLCAmitsurEnriched
