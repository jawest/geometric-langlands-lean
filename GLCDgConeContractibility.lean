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
With a zero object and binary biproducts, the distinguished triangle
identifies this criterion with invertibility of `φ` in the homotopy category.
An inverse representative gives a homotopy equivalence with forward map `φ`.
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

section Invertibility

open CategoryTheory.Limits

variable (R : Type r) [Ring R] [Linear R A]
variable {F G : CochainComplex A ℤ} (φ : F ⟶ G)
local notation "Q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- Lift the inverse in the homotopy category, keeping the given forward chain map.
Only the inverse requires a choice of representative. -/
noncomputable def homotopyEquivOfIsIsoQuotientMap (h : IsIso ((Q).map φ)) :
    HomotopyEquiv F G where
  hom := φ
  inv := (inv ((Q).map φ)).out
  homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp, HomotopyCategory.quotient_map_out, IsIso.hom_inv_id, (Q).map_id])
  homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp, HomotopyCategory.quotient_map_out, IsIso.inv_hom_id, (Q).map_id])

/-- Invertibility of this particular arrow detects a homotopy equivalence
whose forward map is exactly `φ`. -/
theorem isIso_quotient_map_iff_homotopyEquivalences :
    IsIso ((Q).map φ) ↔ homotopyEquivalences A (ComplexShape.up ℤ) φ :=
  ⟨fun h => ⟨homotopyEquivOfIsIsoQuotientMap φ h, rfl⟩,
   fun h => HomotopyCategory.quotient_inverts_homotopyEquivalences A _ φ h⟩

/-- A contractible complementary summand makes the first inclusion a homotopy
equivalence. The inverse is the actual first projection. -/
theorem biprod_inl_homotopyEquivalence_of_contraction
    (U T : CochainComplex A ℤ) [HasBinaryBiproduct U T] (h : Homotopy (𝟙 T) 0) :
    homotopyEquivalences A (ComplexShape.up ℤ) (biprod.inl : U ⟶ U ⊞ T) := by
  refine ⟨⟨biprod.inl, biprod.fst, Homotopy.ofEq biprod.inl_fst, ?_⟩, rfl⟩
  have ht := (h.symm.compLeft (biprod.snd : U ⊞ T ⟶ T)).compRight
    (biprod.inr : T ⟶ U ⊞ T)
  simpa only [comp_zero, zero_comp, Category.comp_id, add_zero, biprod.total] using
    (Homotopy.refl ((biprod.fst : U ⊞ T ⟶ U) ≫ biprod.inl)).add ht

variable [HasBinaryBiproducts A] [HasZeroObject A]

/-- In the distinguished cone triangle the third object vanishes exactly
when the first arrow is invertible in the ordinary homotopy category. -/
theorem cone_contractible_iff_isIso_quotient_map :
    Nonempty (Homotopy (𝟙 (mappingCone φ)) 0) ↔ IsIso ((Q).map φ) :=
  (HomotopyCategory.isZero_quotient_obj_iff (mappingCone φ)).symm.trans
    ((mappingCone.triangleh φ).isZero₃_iff_isIso₁
      (HomotopyCategory.mappingCone_triangleh_distinguished φ))

/-- The single cone target tests invertibility of `φ` modulo chain homotopy. -/
theorem precompose_cone_quasiIso_iff_isIso_quotient_map :
    QuasiIso (precompose (R := R) (G := mappingCone φ) φ) ↔ IsIso ((Q).map φ) := by
  rw [precompose_cone_quasiIso_iff_idClass_eq_zero, linearHomIdClass_eq_zero_iff,
    cone_contractible_iff_isIso_quotient_map]

/-- A successful cone test supplies an inverse chain map and both inverse homotopies. -/
noncomputable def homotopyEquivOfPrecomposeConeQuasiIso
    (h : QuasiIso (precompose (R := R) (G := mappingCone φ) φ)) : HomotopyEquiv F G :=
  homotopyEquivOfIsIsoQuotientMap φ ((precompose_cone_quasiIso_iff_isIso_quotient_map R φ).mp h)

@[simp] theorem homotopyEquivOfPrecomposeConeQuasiIso_hom
    (h : QuasiIso (precompose (R := R) (G := mappingCone φ) φ)) :
    (homotopyEquivOfPrecomposeConeQuasiIso R φ h).hom = φ := rfl

/-- Testing all targets detects precisely Mathlib's chain homotopy equivalences. -/
theorem forall_precompose_quasiIso_iff_homotopyEquivalences :
    (∀ K : CochainComplex A ℤ, QuasiIso (precompose (R := R) (G := K) φ)) ↔
      homotopyEquivalences A (ComplexShape.up ℤ) φ := by
  rw [forall_precompose_quasiIso_iff_precompose_cone, precompose_cone_quasiIso_iff_isIso_quotient_map,
    isIso_quotient_map_iff_homotopyEquivalences]

end Invertibility

end GLCFoundations
