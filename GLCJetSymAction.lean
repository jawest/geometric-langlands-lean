import GLCJetSymBraided

/-! The transported constraints on jets have the ordinary underlying
actions. The two hexagons rotate three tensor factors in opposite orders. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 160
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable {U : Atlas k R s A}
open CategoryTheory.MonoidalCategory
variable (X Y Z : JetsObj U) (x : X.base.M) (y : Y.base.M) (z : Z.base.M)
local notation "I" => 𝟙_ (JetsObj U)

theorem alpha_apply :
    (α_ X Y Z).hom.1 ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z) := rfl

theorem lambda_apply (a : R) : (λ_ X).hom.1 (a ⊗ₜ[R] x) = a • x := rfl

theorem rho_apply (a : R) : (ρ_ X).hom.1 (x ⊗ₜ[R] a) = a • x := rfl

theorem beta_apply : (β_ X Y).hom.1 (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

def forward : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (Z ⊗ X) :=
  (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom

def reverse : X ⊗ (Y ⊗ Z) ⟶ (Z ⊗ X) ⊗ Y :=
  (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv

theorem forward_eq :
    forward X Y Z = ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) :=
  BraidedCategory.hexagon_forward X Y Z

theorem reverse_eq :
    reverse X Y Z = (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) :=
  BraidedCategory.hexagon_reverse X Y Z

theorem forward_apply :
    (forward X Y Z).1 ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = y ⊗ₜ[R] (z ⊗ₜ[R] x) := rfl

theorem reverse_apply :
    (reverse X Y Z).1 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = (z ⊗ₜ[R] x) ⊗ₜ[R] y := rfl

end
end GLCJet.Tower.Sym
