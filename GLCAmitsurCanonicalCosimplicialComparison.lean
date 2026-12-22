import GLCAmitsurCanonicalCosimplicial

open CategoryTheory Simplicial
namespace GLCAmitsurCanonicalCosimplicial
open GLCAmitsurCanonicalDiagram GLCAmitsurCohomologyRows
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

private theorem cochainOf_eq {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
    (L : ℕ → C) (f g : ∀ n : ℕ, L n ⟶ L (n+1))
    (hf : ∀ n, f n ≫ f (n+1) = 0) (hg : ∀ n, g n ≫ g (n+1) = 0)
    (e : ∀ n, f n = g n) :
    CochainComplex.of L f hf = CochainComplex.of L g hg := by
  have eqfg : f = g := funext e
  subst g
  rfl

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable (X : Complex A)

/-- The ordinary alternating coface complex is the same bicomplex used for strict descent. -/
theorem alternating_eq :
    (AlgebraicTopology.alternatingCofaceMapComplex (Complex A)).obj (canonical (B := B) X) =
      bicomplex (diagram (B := B) X) := by
  change CochainComplex.of (fun n => obj (B := B) X n)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD (canonical (B := B) X))
      (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (canonical (B := B) X)) =
    CochainComplex.of (fun n => obj (B := B) X n)
      (differential (diagram (B := B) X)) (differential_square (diagram (B := B) X))
  exact cochainOf_eq _ _ _ _ _ (alternating_read (B := B) X)

/-- Actual finite-diagonal totalization of Mathlib's alternating coface complex. -/
abbrev cosimplicialTotal : Complex A :=
  (HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up).obj
    ((AlgebraicTopology.alternatingCofaceMapComplex (Complex A)).obj (canonical (B := B) X))

/-- The signed total is unchanged by replacing the manually signed row with Mathlib's. -/
def cosimplicialTotalIso : cosimplicialTotal (B := B) X ≅
    GLCAmitsurEffectiveTotal.total (diagram (B := B) X) :=
  (HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up).mapIso
    (eqToIso (alternating_eq (B := B) X))

/-- The augmentation to the actual cosimplicial total. -/
def cosimplicialUnit : X ⟶ cosimplicialTotal (B := B) X :=
  GLCAmitsurCanonicalUnit.unit (B := B) X ≫ (cosimplicialTotalIso (B := B) X).inv

theorem cosimplicialUnit_compare :
    cosimplicialUnit (B := B) X ≫ (cosimplicialTotalIso (B := B) X).hom =
      GLCAmitsurCanonicalUnit.unit (B := B) X := by
  rw [cosimplicialUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem cosimplicialUnit_quasiIso [Module.FaithfullyFlat A B] :
    QuasiIso (cosimplicialUnit (B := B) X) := by
  unfold cosimplicialUnit
  letI := GLCAmitsurCanonicalUnit.unit_quasiIso (B := B) X
  infer_instance

end
end GLCAmitsurCanonicalCosimplicial
