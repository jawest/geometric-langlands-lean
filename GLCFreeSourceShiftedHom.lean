import GLCFreeSourceDerivedHom

/-!
# All shifted ordinary derived morphisms from the free source

The cohomology of the actual mapping complex computes ordinary
derived morphisms into every integer shift of a presented target.
The proof uses the localization functor's shift compatibility and
Mathlib's cohomological shift convention. It does not construct a
DG or stable infinity-categorical localization.
-/

open CategoryTheory
open CategoryTheory.Category
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R] [HasDerivedCategory (ModuleCat R)]

private noncomputable def shiftTargetEquiv
    (G : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ (DerivedCategory.Q.obj G)⟦n⟧) ≃+
      (DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj (G⟦n⟧)) :=
  { Iso.homCongr (Iso.refl _) ((DerivedCategory.Q.commShiftIso n).app G).symm with
    map_add' := by
      intro f g
      simp [Iso.homCongr, Preadditive.add_comp] }

/-- Derived morphisms from the free source to the shift by `n` of a
target are the degree-`n` cohomology group of the target. -/
noncomputable def freeShiftedDerivedHomAddEquiv
    (G : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ (DerivedCategory.Q.obj G)⟦n⟧) ≃+
      G.homology n :=
  (shiftTargetEquiv R G n).trans <|
    (freeDerivedHomAddEquiv R (G := G⟦n⟧)).trans <|
      ((CochainComplex.ShiftSequence.shiftIso (ModuleCat R) n 0 n (add_zero n)).app G).toLinearEquiv.toAddEquiv

private theorem freeDerivedHomAddEquiv_comp_map
    {G H : CochainComplex (ModuleCat R) ℤ}
    (f : DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G) (g : G ⟶ H) :
    freeDerivedHomAddEquiv R (f ≫ DerivedCategory.Q.map g) =
      (HomologicalComplex.homologyMap g 0).hom (freeDerivedHomAddEquiv R f) := by
  change evalFreeDerived R (f ≫ DerivedCategory.Q.map g) = _
  rw [evalFreeDerived_comp]
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat R) 0
  have h := e.hom.naturality g
  change (DerivedCategory.homologyFunctor (ModuleCat R) 0).map (DerivedCategory.Q.map g) ≫
    (e.app H).hom = (e.app G).hom ≫ HomologicalComplex.homologyMap g 0 at h
  change ((e.app G).inv ≫
    (DerivedCategory.homologyFunctor (ModuleCat R) 0).map (DerivedCategory.Q.map g) ≫
    (e.app H).hom).hom (evalFreeDerived R f) = _
  rw [h, Iso.inv_hom_id_assoc]
  rfl

/-- The shifted comparison commutes with maps of target complexes. -/
theorem freeShiftedDerivedHomAddEquiv_comp_map
    {G H : CochainComplex (ModuleCat R) ℤ} (n : ℤ)
    (f : DerivedCategory.Q.obj (unitComplex R) ⟶ (DerivedCategory.Q.obj G)⟦n⟧) (g : G ⟶ H) :
    freeShiftedDerivedHomAddEquiv R H n (f ≫ (DerivedCategory.Q.map g)⟦n⟧') =
      (HomologicalComplex.homologyMap g n).hom (freeShiftedDerivedHomAddEquiv R G n f) := by
  let e := CochainComplex.ShiftSequence.shiftIso (ModuleCat R) n 0 n (add_zero n)
  let u := (DerivedCategory.Q.commShiftIso n).inv.app G
  let v := (DerivedCategory.Q.commShiftIso n).inv.app H
  change (e.app H).hom.hom (freeDerivedHomAddEquiv R (𝟙 _ ≫ (f ≫ _) ≫ v)) =
    (HomologicalComplex.homologyMap g n).hom
      ((e.app G).hom.hom (freeDerivedHomAddEquiv R (𝟙 _ ≫ f ≫ u)))
  rw [id_comp, id_comp]
  have h : (f ≫ (DerivedCategory.Q.map g)⟦n⟧') ≫ v =
      (f ≫ u) ≫ DerivedCategory.Q.map (g⟦n⟧') := by
    simpa only [assoc, v, u] using
      congrArg (fun t => f ≫ t) (DerivedCategory.Q.commShiftIso_inv_naturality g n)
  rw [h, freeDerivedHomAddEquiv_comp_map]
  have he := e.hom.naturality g
  change HomologicalComplex.homologyMap (g⟦n⟧') 0 ≫ (e.app H).hom =
    (e.app G).hom ≫ HomologicalComplex.homologyMap g n at he
  change (HomologicalComplex.homologyMap (g⟦n⟧') 0 ≫ (e.app H).hom).hom
    (freeDerivedHomAddEquiv R (f ≫ u)) =
      ((e.app G).hom ≫ HomologicalComplex.homologyMap g n).hom
        (freeDerivedHomAddEquiv R (f ≫ u))
  rw [he]
  rfl

/-- The comparison expressed directly in terms of cohomology of
the scalar-linear mapping complex. -/
noncomputable def freeShiftedDerivedHomMappingAddEquiv
    (G : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ (DerivedCategory.Q.obj G)⟦n⟧) ≃+
      (linearHomComplex R (unitComplex R) G).homology n :=
  (freeShiftedDerivedHomAddEquiv R G n).trans
    ((mappingUnitHomologyNatIso R n).app G).symm.toLinearEquiv.toAddEquiv

/-- Postcomposition acts on shifted derived morphisms exactly as
postcomposition on mapping-complex cohomology. -/
theorem freeShiftedDerivedHomMappingAddEquiv_comp_map
    {G H : CochainComplex (ModuleCat R) ℤ} (n : ℤ)
    (f : DerivedCategory.Q.obj (unitComplex R) ⟶ (DerivedCategory.Q.obj G)⟦n⟧) (g : G ⟶ H) :
    freeShiftedDerivedHomMappingAddEquiv R H n (f ≫ (DerivedCategory.Q.map g)⟦n⟧') =
      (HomologicalComplex.homologyMap (postcompose (R := R) (F := unitComplex R) g) n).hom
        (freeShiftedDerivedHomMappingAddEquiv R G n f) := by
  let e := mappingUnitHomologyNatIso R n
  change (e.app H).inv.hom (freeShiftedDerivedHomAddEquiv R H n (f ≫ _)) = _
  rw [freeShiftedDerivedHomAddEquiv_comp_map]
  have h := e.inv.naturality g
  change HomologicalComplex.homologyMap g n ≫ (e.app H).inv =
    (e.app G).inv ≫ HomologicalComplex.homologyMap (postcompose (R := R)
      (F := unitComplex R) g) n at h
  change (HomologicalComplex.homologyMap g n ≫ (e.app H).inv).hom
    (freeShiftedDerivedHomAddEquiv R G n f) =
      ((e.app G).inv ≫ HomologicalComplex.homologyMap (postcompose (R := R)
        (F := unitComplex R) g) n).hom (freeShiftedDerivedHomAddEquiv R G n f)
  rw [h]
  rfl

variable (k : Type*) [Field k] [HasDerivedCategory (ModuleCat k)]

private noncomputable abbrev negativeField :=
  singleAt (ModuleCat.of k k) (-1)

/-- The negative-degree cycle gives a specific shifted derived morphism. -/
noncomputable def negativeFieldDerivedMap :
    DerivedCategory.Q.obj (unitComplex k) ⟶ (DerivedCategory.Q.obj (negativeField k))⟦(-1 : ℤ)⟧ :=
  (freeShiftedDerivedHomMappingAddEquiv k (negativeField k) (-1)).symm (fieldMappingClass k)

theorem negativeFieldDerivedMap_ne_zero : negativeFieldDerivedMap k ≠ 0 := by
  intro h
  apply fieldMappingClass_ne_zero k
  have eq := congrArg (freeShiftedDerivedHomMappingAddEquiv k (negativeField k) (-1)) h
  simpa [negativeFieldDerivedMap] using eq

/-- The shifted ordinary derived morphism groups of the one-term
field example vanish in all other degrees. -/
theorem negativeFieldDerivedMap_other_degree (n : ℤ) (hn : n ≠ -1)
    (f : DerivedCategory.Q.obj (unitComplex k) ⟶ (DerivedCategory.Q.obj (negativeField k))⟦n⟧) :
    f = 0 := by
  let e := freeShiftedDerivedHomMappingAddEquiv k (negativeField k) n
  apply e.injective
  rw [map_zero]
  have hz := fieldMapping_isZero_homology k n hn
  have hm : ModuleCat.ofHom
      ({ toFun := fun r => r • e f
         map_add' := fun r s => add_smul r s (e f)
         map_smul' := fun r s => mul_smul r s (e f) } :
        k →ₗ[k] (fieldMapping k).homology n) = 0 := hz.eq_of_tgt _ _
  have h := congrArg (fun (φ : ModuleCat.of k k ⟶ (fieldMapping k).homology n) => φ.hom 1) hm
  simpa using h

end GLCFoundations
