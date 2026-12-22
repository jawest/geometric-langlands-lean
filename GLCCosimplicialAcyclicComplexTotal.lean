import GLCCosimplicialRightDerivedLimit

open CategoryTheory CategoryTheory.Limits Simplicial
open GLCCosimplicialResolutionBicomplex GLCCosimplicialResolutionLimitComparison
open GLCCosimplicialRightDerivedLimit GLCFirstQuadrantBottom

noncomputable section
universe u
namespace GLCCosimplicialAcyclicComplexTotal
variable {R : Type u} [CommRing R]

local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

local instance : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} R) :=
  GLCSimplexCofreeCochains.enoughInjectives (A := R)

variable (X : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ)

/-- The actual ordinary limit applied degreewise to a cosimplicial cochain complex. -/
abbrev degreewiseLimit : CochainComplex (ModuleCat.{u} R) ℕ :=
  ((cosimplicialLim (R := R)).mapHomologicalComplex up).obj X

/-- The actual alternating coface bicomplex for an arbitrary nonnegative cochain complex. -/
abbrev bicomplex :
    HomologicalComplex₂ (ModuleCat.{u} R) up up :=
  ((alternating (R := R)).mapHomologicalComplex up).obj X

/-- Each degreewise limit is the kernel in vertical degree zero, compatibly
with every cochain differential. -/
def bottom : Bottom (bicomplex X) (degreewiseLimit X) where
  ι n := limit.π (X.X n) ⦋0⦌
  closed n := limπ_closed _
  universal n := limπ_kernel _
  comm n := by
    change limit.π (X.X n) ⦋0⦌ ≫ (X.d n (n+1)).app ⦋0⦌ =
      limMap (X.d n (n+1)) ≫ limit.π (X.X (n+1)) ⦋0⦌
    rw [limMap_π]

/-- If every term is acyclic for ordinary cosimplicial limits, the actual
degreewise limit complex maps quasi-isomorphically to the signed alternating
total. This is a bounded-below comparison with a termwise acyclicity condition. -/
theorem limit_to_total_of_acyclic
    (h : ∀ q p, IsZero (((cosimplicialLim (R := R)).rightDerived (p+1)).obj (X.X q))) :
    QuasiIso (bottomMap (bottom X)) := by
  apply bottomMap_quasiIso
  intro q p
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact (h q p).of_iso ((rightDerivedLimitNatIso (R := R) (p+1)).app (X.X q)).symm

theorem limit_to_total_natural {Y : CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ}
    (f : X ⟶ Y) :
    bottomMap (bottom X) ≫ HomologicalComplex₂.total.map
      (((alternating (R := R)).mapHomologicalComplex up).map f) up =
    (((cosimplicialLim (R := R)).mapHomologicalComplex up).map f) ≫ bottomMap (bottom Y) := by
  ext n : 1
  change ((bottom X).ι n ≫ (bicomplex X).ιTotal up n 0 n rfl) ≫ _ =
    limMap (f.f n) ≫ (limit.π (Y.X n) ⦋0⦌ ≫ _)
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc,
    ← Category.assoc, limMap_π]
  rfl

end GLCCosimplicialAcyclicComplexTotal
