import GLCMappingUnit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The free rank-one mapping functor descends to the derived category

The result is a localization in the target variable of an actual
linear mapping complex. The source is fixed to the free module in
degree zero. The localization used here is Mathlib's ordinary
derived category; this file does not construct a DG localization.
-/

open CategoryTheory
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R]

/-- Mapping from the free rank-one module in degree zero preserves
and reflects quasi-isomorphisms of targets. -/
theorem quasiIso_mappingUnit_iff {G H : CochainComplex (ModuleCat R) ℤ} (f : G ⟶ H) :
    QuasiIso ((mappingInTarget R (unitComplex R)).map f) ↔ QuasiIso f := by
  let e := mappingUnitNatIso R
  have h := e.hom.naturality f
  change (mappingInTarget R (unitComplex R)).map f ≫ (e.app H).hom =
    (e.app G).hom ≫ f at h
  rw [← quasiIso_iff_comp_right ((mappingInTarget R (unitComplex R)).map f) (e.app H).hom,
    h, quasiIso_iff_comp_left]

variable [HasDerivedCategory (ModuleCat R)]

/-- After localization of the output, the chain-level functor inverts
the quasi-isomorphisms in the input. -/
theorem mappingUnit_inverts :
    (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).IsInvertedBy
      (mappingInTarget R (unitComplex R) ⋙ DerivedCategory.Q) := by
  intro G H f hf
  letI : QuasiIso ((mappingInTarget R (unitComplex R)).map f) :=
    (quasiIso_mappingUnit_iff R f).2 hf
  change IsIso (DerivedCategory.Q.map ((mappingInTarget R (unitComplex R)).map f))
  infer_instance

/-- The ordinary derived target functor obtained by localization. -/
noncomputable def derivedMappingUnit : DerivedCategory (ModuleCat R) ⥤
    DerivedCategory (ModuleCat R) :=
  Localization.lift _ (mappingUnit_inverts R) DerivedCategory.Q

/-- The chosen localized functor recovers the original mapping complex
after applying the localization functor. -/
noncomputable def derivedMappingUnit_fac :
    DerivedCategory.Q ⋙ derivedMappingUnit R ≅
      mappingInTarget R (unitComplex R) ⋙ DerivedCategory.Q :=
  Localization.fac _ (mappingUnit_inverts R) DerivedCategory.Q

/-- Evaluation at one descends to a natural isomorphism with the identity. -/
noncomputable def derivedMappingUnitIso :
    derivedMappingUnit R ≅ 𝟭 (DerivedCategory (ModuleCat R)) := by
  let W := HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
  let Q := DerivedCategory.Q (C := ModuleCat R)
  let F := mappingInTarget R (unitComplex R) ⋙ Q
  letI : Localization.Lifting Q W F (derivedMappingUnit R) :=
    ⟨derivedMappingUnit_fac R⟩
  letI : Localization.Lifting Q W Q (𝟭 _) := ⟨Functor.rightUnitor Q⟩
  exact Localization.liftNatIso Q W F Q (derivedMappingUnit R) (𝟭 _)
    (isoWhiskerRight (mappingUnitNatIso R) Q ≪≫ Functor.leftUnitor Q)

/-- On each presented complex the localized comparison really is evaluation
at one, transported along the chosen localization factorization. -/
theorem derivedMappingUnitIso_app (G : CochainComplex (ModuleCat R) ℤ) :
    (derivedMappingUnitIso R).hom.app (DerivedCategory.Q.obj G) =
      (derivedMappingUnit_fac R).hom.app G ≫
        DerivedCategory.Q.map (evalUnitIso R G).hom := by
  simp [derivedMappingUnitIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.iso]
  rfl

end GLCFoundations
