import GLCFieldBasisCoproduct
import GLCFreeSourceCompact
import GLCCoproductCompactness
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The compact objects over a field are precisely the perfect objects

This is the ordinary additive coproduct criterion in the unbounded
derived category. It does not assert a stable Ind universal property.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

set_option warningAsError true

universe u

namespace GLCFoundations

variable {k : Type u} [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

local notation "D" => DerivedCategory (ModuleCat k)
local notation "Q" => DerivedCategory.Q (C := ModuleCat k)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat k)
local notation "K₀" => ModuleCat.of k k

private noncomputable abbrev homFrom (X : D) := preadditiveCoyoneda.obj (Opposite.op X)

/-- The field in degree `i` is the degree-zero field shifted by `-i`. -/
noncomputable def fieldTermDerivedShiftIso (i : ℤ) :
    (shiftFunctor D (-i)).obj ((Q).obj (unitComplex k)) ≅ (Q).obj (fieldTerm k i) := by
  let S := DerivedCategory.singleFunctors (ModuleCat k)
  let A := K₀
  let z (n : ℤ) := ((SingleFunctors.evaluation _ _ n).mapIso
    (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat k))).app A
  exact (shiftFunctor D (-i)).mapIso (z 0).symm ≪≫
    (S.shiftIso (-i) i 0 (by omega)).app A ≪≫ z i

private noncomputable def shiftHomIso (i : ℤ) (X : D) :
    homFrom ((shiftFunctor D (-i)).obj X) ≅ shiftFunctor D i ⋙ homFrom X := by
  let E := shiftEquiv' D (-i) i (neg_add_cancel i)
  letI : E.inverse.Additive := (inferInstance : (shiftFunctor D i).Additive)
  let a := E.toAdjunction
  refine NatIso.ofComponents (fun Y => ?_) (fun {_ _} f => ?_)
  · let h : ((shiftFunctor D (-i)).obj X ⟶ Y) →+ (X ⟶ (shiftFunctor D i).obj Y) :=
      { toFun := fun g => a.homEquiv X Y g
        map_zero' := by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
        map_add' := fun f g => by
          rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
            Functor.map_add, Preadditive.comp_add] }
    exact (AddEquiv.ofBijective h (a.homEquiv X Y).bijective).toAddCommGrpIso
  · apply AddCommGrp.ext
    intro g
    exact a.homEquiv_naturality_right g f

/-- Additive maps from a one-term field commute with small coproducts in every degree. -/
theorem fieldTermDerived_preservesCoproducts (J : Type u) (i : ℤ) :
    PreservesColimitsOfShape (Discrete J) (homFrom ((Q).obj (fieldTerm k i))) := by
  letI : PreservesColimitsOfShape (Discrete J) (homFrom ((Q).obj (unitComplex k))) :=
    freeDerivedCoyoneda_preservesCoproducts k J
  letI : PreservesColimitsOfShape (Discrete J)
      (homFrom ((shiftFunctor D (-i)).obj ((Q).obj (unitComplex k)))) :=
    preservesColimitsOfShape_of_natIso (shiftHomIso i ((Q).obj (unitComplex k))).symm
  exact preservesColimitsOfShape_of_natIso
    (preadditiveCoyoneda.mapIso (fieldTermDerivedShiftIso i).symm.op)

private noncomputable def mapCofanIsColimit {C E : Type*} [Category C] [Category E]
    {J : Type*} {F : J → C} {t : Cofan F} (ht : IsColimit t) (G : C ⥤ E)
    [PreservesColimitsOfShape (Discrete J) G] :
    IsColimit (Cofan.mk (G.obj t.pt) (fun j => G.map (t.inj j))) := by
  let a := Discrete.functor F ⋙ G
  let b := Discrete.functor (fun j => G.obj (F j))
  let e : a ≅ b := Discrete.natIso (fun _ => Iso.refl _)
  refine (IsColimit.precomposeHomEquiv e _) ?_
  refine (isColimitOfPreserves G ht).ofIsoColimit (Cocones.ext (Iso.refl _) ?_)
  rintro ⟨j⟩
  change G.map (t.inj j) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (t.inj j)
  rw [comp_id, id_comp]

omit [HasDerivedCategory.{u} (ModuleCat.{u} k)] in
private theorem fieldIsZero_subsingleton {M : ModuleCat.{u} k} (hM : IsZero M) :
    Subsingleton M := by
  have h : (𝟙 M) = (0 : M ⟶ M) := hM.eq_of_src _ _
  have hz (x : M) : x = 0 := congrArg (fun f : M ⟶ M => f.hom x) h
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private noncomputable def fieldTermHomologyIso (i j : ℤ) :
    (H j).obj ((Q).obj (fieldTerm k i)) ≅ (fieldTerm k i).homology j :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat k) j).app (fieldTerm k i)

private theorem fieldTermHomology_isZero (i j : ℤ) (h : j ≠ i) :
    IsZero ((H j).obj ((Q).obj (fieldTerm k i))) :=
  (isZero_single_obj_homology (ComplexShape.up ℤ) i K₀ j h).of_iso (fieldTermHomologyIso i j)

private theorem fieldTermHomology_finite (i j : ℤ) :
    FiniteDimensional k ((H j).obj ((Q).obj (fieldTerm k i))) := by
  by_cases h : j = i
  · subst j
    let e := fieldTermHomologyIso (k := k) i i ≪≫
      singleObjHomologySelfIso (ComplexShape.up ℤ) i K₀
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
  · letI := fieldIsZero_subsingleton (fieldTermHomology_isZero (k := k) i j h)
    infer_instance

omit [HasDerivedCategory.{u} (ModuleCat.{u} k)] in
private theorem fieldFiniteCofan_finite {J : Type u} [Finite J]
    {V : J → ModuleCat.{u} k} (t : Cofan V) (ht : IsColimit t)
    (h : ∀ j, FiniteDimensional k (V j)) : FiniteDimensional k t.pt := by
  classical
  letI := Fintype.ofFinite J
  let b := Bicone.ofColimitCocone ht
  have total : (∑ j : J, b.π j ≫ b.ι j) = 𝟙 t.pt := by
    apply Cofan.IsColimit.hom_ext ht
    intro j
    change b.ι j ≫ _ = b.ι j ≫ _
    simp_rw [Preadditive.comp_sum, ← assoc, b.ι_π, dite_comp]
    simp
    exact (comp_id (b.ι j)).symm
  let P : t.pt →ₗ[k] (∀ j, V j) := LinearMap.pi (fun j => (b.π j).hom)
  have hinj : Function.Injective P := by
    intro x y he
    let make (v : t.pt) : K₀ ⟶ t.pt :=
      ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).smulRight v)
    have hπ (j : J) : make x ≫ b.π j = make y ≫ b.π j := by
      have eq := congrFun he j
      change (b.π j).hom x = (b.π j).hom y at eq
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (b.π j).hom (r • x) = (b.π j).hom (r • y)
      rw [map_smul, map_smul, eq]
    have hh : make x = make y := by
      have heq (z : t.pt) : make z = ∑ j : J, (make z ≫ b.π j) ≫ b.ι j := by
        simp only [assoc, ← Preadditive.comp_sum, total, comp_id]
      rw [heq x, heq y]
      exact Finset.sum_congr rfl (fun j _ => by rw [hπ])
    have heval := congrArg (fun f : K₀ ⟶ t.pt => f.hom 1) hh
    simpa [make, LinearMap.smulRight_apply] using heval
  letI : ∀ j, FiniteDimensional k (V j) := h
  exact FiniteDimensional.of_injective P hinj

/-- A finite coproduct of arbitrarily shifted one-term fields is perfect. -/
theorem fieldFiniteCofan_perfect {J : Type u} [Finite J] (n : J → ℤ)
    (t : Cofan (fun j => (Q).obj (fieldTerm k (n j)))) (ht : IsColimit t) :
    FieldPerfect t.pt := by
  classical
  letI := Fintype.ofFinite J
  let S := insert 0 (Finset.univ.image n)
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  apply (fieldPerfect_iff_boundedCohomology t.pt).mpr
  refine ⟨fun i => ?_, S.min' hS, S.max' hS, fun i hi => ?_⟩
  · letI : PreservesColimitsOfShape (Discrete J) (H i) := derivedHomology_preservesCoproducts i
    exact fieldFiniteCofan_finite _ (mapCofanIsColimit ht (H i))
      (fun j => fieldTermHomology_finite (n j) i)
  · letI : PreservesColimitsOfShape (Discrete J) (H i) := derivedHomology_preservesCoproducts i
    have hcol := mapCofanIsColimit ht (H i)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Cofan.IsColimit.hom_ext hcol
    intro j
    have hm : n j ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hlo := Finset.min'_le S (n j) hm
    have hhi := Finset.le_max' S (n j) hm
    exact (fieldTermHomology_isZero (n j) i (by omega)).eq_of_src _ _

/-- Perfectness over a field passes to retracts, as seen on cohomology. -/
theorem fieldPerfect_of_retract {X Y : D} (s : X ⟶ Y) (p : Y ⟶ X)
    (e : s ≫ p = 𝟙 X) (h : FieldPerfect Y) : FieldPerfect X := by
  obtain ⟨hf, lo, hi, hz⟩ := (fieldPerfect_iff_boundedCohomology Y).mp h
  apply (fieldPerfect_iff_boundedCohomology X).mpr
  refine ⟨fun i => ?_, lo, hi, fun i hi' => ?_⟩
  · letI : FiniteDimensional k ((H i).obj Y) := hf i
    have hcomp : (H i).map s ≫ (H i).map p = 𝟙 _ := by
      rw [← Functor.map_comp, e]
      exact (H i).map_id X
    have hinj : Function.Injective ((H i).map s).hom := by
      apply Function.LeftInverse.injective (g := ((H i).map p).hom)
      intro x
      exact congrArg (fun f : (H i).obj X ⟶ (H i).obj X => f.hom x) hcomp
    exact FiniteDimensional.of_injective ((H i).map s).hom hinj
  · apply (IsZero.iff_id_eq_zero _).mpr
    rw [← (H i).map_id X, ← e, Functor.map_comp, (hz i hi').eq_of_tgt ((H i).map s) 0, zero_comp]

/-- A perfect object has the finite-support property for every small coproduct shape. -/
theorem fieldPerfect_finiteSupport (J : Type u) (X : D) (h : FieldPerfect X) :
    CoproductFiniteSupport J X := by
  letI : HasCoproductsOfShape J D := derived_hasCoproducts
  obtain ⟨I, hf, legs, ⟨ht⟩⟩ := fieldPerfect_hasFiniteBasisPresentation X h
  letI := hf
  intro _ t hc f
  exact (coproductFiniteSupport_of_finiteCofan (J := J) (Cofan.mk X legs) ht
    (fun l => (coproductCompact_iff_finiteSupport J _).mp
      (fieldTermDerived_preservesCoproducts J l.1))) t hc f

/-- Conversely, ordinary coproduct compactness forces perfectness over a field. -/
theorem fieldPerfect_of_finiteSupport (X : D) (h : ∀ J : Type u, CoproductFiniteSupport J X) :
    FieldPerfect X := by
  obtain ⟨I, legs, ⟨ht⟩⟩ := fieldDerived_hasBasisPresentation X
  obtain ⟨s, q, ⟨hq⟩, ι, p, e⟩ :=
    coproductFiniteSupport_retract_finite (Cofan.mk X legs) ht (h (Sigma I))
  exact fieldPerfect_of_retract ι p e (fieldFiniteCofan_perfect (fun j : s => j.1.1) q hq)

/-- Perfectness is equivalent to ordinary triangulated compactness:
additive maps out of the object commute with every small coproduct. -/
theorem fieldPerfect_iff_coproductCompact (X : D) :
    FieldPerfect X ↔ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (homFrom X) := by
  constructor
  · intro h J
    letI : HasCoproductsOfShape J D := derived_hasCoproducts
    exact (coproductCompact_iff_finiteSupport J X).mpr (fieldPerfect_finiteSupport J X h)
  · intro h
    apply fieldPerfect_of_finiteSupport X
    intro J F t ht f
    letI : HasCoproductsOfShape J D := derived_hasCoproducts
    exact ((coproductCompact_iff_finiteSupport J X).mp (h J)) t ht f

end GLCFoundations
