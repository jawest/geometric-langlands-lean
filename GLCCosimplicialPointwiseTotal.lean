import GLCCosimplicialResolutionBicomplex
import GLCFirstQuadrantTotalFlipNaturality

open CategoryTheory
open GLCCosimplicialResolutionBicomplex GLCFirstQuadrantTotalFlipNaturality
noncomputable section
universe u
namespace GLCCosimplicialPointwiseTotal
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {X Y : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ}

abbrev evaluate (p : ℕ) :=
  (valueAt (R := R) p).mapHomologicalComplex up

abbrev cofaceBicomplex : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ ⥤
    HomologicalComplex₂ (ModuleCat.{u} R) up up :=
  (alternating (R := R)).mapHomologicalComplex up

abbrev cofaceTotal (X : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ) :=
  (((cofaceBicomplex (R := R)).obj X)).total up

abbrev totalMap (f : X ⟶ Y) : cofaceTotal X ⟶ cofaceTotal Y :=
  HomologicalComplex₂.total.map ((cofaceBicomplex (R := R)).map f) up

theorem rowAt_eq (X : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ) (p : ℕ) :
    ((cofaceBicomplex (R := R)).obj X).flip.X p = (evaluate (R := R) p).obj X := rfl

/-- Pointwise quasi-isomorphisms of strict nonnegative cosimplicial
complexes induce quasi-isomorphisms on their actual signed totals. -/
theorem totalMap_quasiIso (f : X ⟶ Y) (h : ∀ p, QuasiIso ((evaluate (R := R) p).map f)) :
    QuasiIso (totalMap f) := by
  apply total_quasiIso_of_rows
  intro p
  exact h p

end GLCCosimplicialPointwiseTotal
