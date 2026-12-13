import GLCDgSourceCone
import GLCDgMappingBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Detecting contractible source cones by their identity class

For a complex `X`, the identity represents a class in the actual module
`H⁰ Hom(X,X)`. Its vanishing is equivalent to a chain homotopy from the
identity to zero. A contraction of `X` induces one on every `Hom(X,K)`.
For `X = Cone(φ)`, the signed cone criterion therefore reduces testing
precomposition at all targets to testing it at the cone itself.
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex HomologicalComplex

set_option warningAsError true
universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]

section Linear

variable (R : Type r) [Ring R] [Linear R A] (X : CochainComplex A ℤ)

private abbrev endShort := (linearHomComplex R X X).sc' (-1) 0 1

private noncomputable def endHomologyIso :
    (linearHomComplex R X X).homology 0 ≅ (endShort R X).moduleCatHomology :=
  (linearHomComplex R X X).homologyIsoSc' (-1) 0 1
    (ComplexShape.prev_eq' _ (by decide : (ComplexShape.up ℤ).Rel (-1) 0))
    (ComplexShape.next_eq' _ (by decide : (ComplexShape.up ℤ).Rel 0 1)) ≪≫
      (endShort R X).moduleCatHomologyIso

private def idCycle : LinearMap.ker (endShort R X).g.hom :=
  ⟨Cochain.ofHom (𝟙 X), by change δ 0 1 (Cochain.ofHom (𝟙 X)) = 0; simp⟩

/-- The identity cycle projected to degree-zero cohomology of the full endomorphism complex. -/
noncomputable def linearHomIdClass : (linearHomComplex R X X).homology 0 :=
  (endHomologyIso R X).symm.toLinearEquiv (Submodule.Quotient.mk (idCycle R X))

/-- The identity class vanishes exactly when the complex admits a contracting homotopy. -/
theorem linearHomIdClass_eq_zero_iff :
    linearHomIdClass R X = 0 ↔ Nonempty (Homotopy (𝟙 X) 0) := by
  unfold linearHomIdClass
  rw [map_eq_zero_iff _ (endHomologyIso R X).symm.toLinearEquiv.injective,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(Cochain.equivHomotopy (𝟙 X) 0).symm ⟨a, ?_⟩⟩
    rw [Cochain.ofHom_zero, add_zero]
    exact (congrArg Subtype.val ha).symm
  · rintro ⟨h⟩
    refine ⟨Cochain.ofHomotopy h, Subtype.ext ?_⟩
    change δ (-1) 0 (Cochain.ofHomotopy h) = Cochain.ofHom (𝟙 X)
    rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero]

/-- A contraction in the source contracts the full mapping complex in every degree. -/
theorem linearHom_acyclic_of_contraction (K : CochainComplex A ℤ) (h : Homotopy (𝟙 X) 0) :
    (linearHomComplex R X K).Acyclic := by
  have hc : Homotopy (𝟙 (linearHomComplex R X K)) 0 := by
    simpa only [precompose_id, precompose_zero] using
      precomposeHomotopy (R := R) (G := K) h
  intro n
  rw [exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero]
  simpa only [homologyMap_id, homologyMap_zero] using hc.homologyMap_eq n

variable {F G : CochainComplex A ℤ} (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- Testing precomposition just at the cone detects its identity class. -/
theorem precompose_cone_quasiIso_iff_idClass_eq_zero :
    QuasiIso (precompose (R := R) (G := mappingCone φ) φ) ↔
      linearHomIdClass R (mappingCone φ) = 0 := by
  rw [precompose_quasiIso_iff_linearHomSourceCone_acyclic]
  constructor
  · intro h
    have e := (Limits.IsZero.iff_id_eq_zero _).mp (h 0).isZero_homology
    exact congrArg (fun f => f.hom (linearHomIdClass R (mappingCone φ))) e
  · intro h
    obtain ⟨hc⟩ := (linearHomIdClass_eq_zero_iff R _).mp h
    exact linearHom_acyclic_of_contraction R _ _ hc

/-- Precomposition is a quasi-isomorphism for every target if and only if the
identity on the mapping cone is chain homotopic to zero. -/
theorem forall_precompose_quasiIso_iff_cone_contractible :
    (∀ K : CochainComplex A ℤ, QuasiIso (precompose (R := R) (G := K) φ)) ↔
      Nonempty (Homotopy (𝟙 (mappingCone φ)) 0) := by
  constructor
  · intro h
    exact (linearHomIdClass_eq_zero_iff R _).mp
      ((precompose_cone_quasiIso_iff_idClass_eq_zero R φ).mp (h _))
  · rintro ⟨hc⟩ K
    exact (precompose_quasiIso_iff_linearHomSourceCone_acyclic R K φ).mpr
      (linearHom_acyclic_of_contraction R _ K hc)

/-- The cone itself is a sufficient single target for the universal test. -/
theorem forall_precompose_quasiIso_iff_precompose_cone :
    (∀ K : CochainComplex A ℤ, QuasiIso (precompose (R := R) (G := K) φ)) ↔
      QuasiIso (precompose (R := R) (G := mappingCone φ) φ) := by
  rw [forall_precompose_quasiIso_iff_cone_contractible,
    precompose_cone_quasiIso_iff_idClass_eq_zero, linearHomIdClass_eq_zero_iff]

end Linear

/-- For the commutative scalars of the dg model, vanishing in the homology module
is equality of the identity and zero arrows in the model's ordinary H⁰ category. -/
theorem linearHomIdClass_eq_zero_iff_hZero (R : Type r) [CommRing R] [Linear R A]
    (X : CochainComplex A ℤ) :
    linearHomIdClass R X = 0 ↔
      (cochainDgModel R).hZeroClass (cochainCycleOfHom R (𝟙 X)) =
        (cochainDgModel R).hZeroClass (cochainCycleOfHom R (0 : X ⟶ X)) := by
  rw [linearHomIdClass_eq_zero_iff, cochainHZeroClass_eq_iff_homotopy]

end GLCFoundations
