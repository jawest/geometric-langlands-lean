import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Cohomology commutes with exact colimits of cochain complexes

The calculation uses the degreewise colimit complex and applies
the colimit functor to the short complex of three diagrams. It gives
a chain-level prerequisite for derived compactness; it does not
assert that the localization functor preserves these colimits.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true

namespace GLCFoundations
universe u

variable {J C : Type*} [Category J] [Category C] [Abelian C]

variable (F : J ⥤ CochainComplex C ℤ) (n : ℤ)

private abbrev degree (p : ℤ) := F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) p

private def diff (p q : ℤ) : degree F p ⟶ degree F q where
  app j := (F.obj j).d p q
  naturality _ _ g := (F.map g).comm p q

private noncomputable def diagramShort : ShortComplex (J ⥤ C) :=
  ShortComplex.mk (diff F ((ComplexShape.up ℤ).prev n) n)
    (diff F n ((ComplexShape.up ℤ).next n)) (by ext j; exact (F.obj j).d_comp_d _ _ _)

private abbrev ev (j : J) : (J ⥤ C) ⥤ C := (evaluation J C).obj j

private def evMap {i j : J} (g : i ⟶ j) : ev (C := C) i ⟶ ev (C := C) j :=
  (evaluation J C).map g

private noncomputable instance (j : J) : PreservesFiniteLimits (ev (C := C) j) :=
  ⟨fun _ _ _ => inferInstance⟩

private noncomputable instance (j : J) : PreservesFiniteColimits (ev (C := C) j) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem diagramShort_eval_map {i j : J} (g : i ⟶ j) :
    (diagramShort F n).mapNatTrans (evMap (C := C) g) =
      (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map (F.map g) := rfl

/-- Homology in the category of diagrams is computed pointwise. -/
private noncomputable def diagramHomologyIso :
    F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n ≅
      (diagramShort F n).homology :=
  NatIso.ofComponents (fun j => (diagramShort F n).mapHomologyIso (ev j)) (by
    intro i j g
    change ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map (F.map g)) ≫ _ = _
    rw [← diagramShort_eval_map F n g, ShortComplex.homologyMap_mapNatTrans]
    simp only [assoc, Iso.inv_hom_id, comp_id]
    rfl)

variable [HasColimitsOfShape J C]

private noncomputable abbrev degreewiseColimit := (HomologicalComplex.coconeOfHasColimitEval F).pt

variable [HasExactColimitsOfShape J C]

/-- The actual degreewise colimit computes the colimit of cohomology
for any diagram shape with exact colimits in the coefficient category. -/
noncomputable def exactColimitHomologyIso :
    (degreewiseColimit F).homology n ≅
      colimit (F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) :=
  (diagramShort F n).mapHomologyIso colim ≪≫
    (colim (J := J) (C := C)).mapIso (diagramHomologyIso F n).symm

private noncomputable def colimitLeg (j : J) : ev (C := C) j ⟶ colim where
  app K := colimit.ι K j
  naturality _ _ f := (ι_colimMap f j).symm

/-- The cohomology comparison intertwines the degreewise colimit legs
with the legs of the cohomology colimit. -/
theorem exactColimitHomologyIso_ι (j : J) :
    HomologicalComplex.homologyMap ((HomologicalComplex.coconeOfHasColimitEval F).ι.app j) n ≫
      (exactColimitHomologyIso F n).hom =
    colimit.ι (F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) j := by
  let S := diagramShort F n
  let e := diagramHomologyIso F n
  change ShortComplex.homologyMap (S.mapNatTrans (colimitLeg j)) ≫
    (S.mapHomologyIso colim).hom ≫ colimMap e.inv = _
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [assoc, Iso.inv_hom_id_assoc]
  change e.hom.app j ≫ colimit.ι S.homology j ≫ colimMap e.inv = _
  rw [ι_colimMap]
  simp

/-- Cohomology of a chosen colimit complex is the colimit of the
cohomology diagram. -/
noncomputable def colimitHomologyIso :
    (colimit F).homology n ≅
      colimit (F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso
      ((colimit.isColimit F).coconePointUniqueUpToIso
        (HomologicalComplex.isColimitCoconeOfHasColimitEval F)) ≪≫
    exactColimitHomologyIso F n

/-- The chosen-colimit comparison is also compatible with every
canonical structure map. -/
theorem colimitHomologyIso_ι (j : J) :
    HomologicalComplex.homologyMap (colimit.ι F j) n ≫ (colimitHomologyIso F n).hom =
      colimit.ι (F ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) j := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let a := (colimit.isColimit F).coconePointUniqueUpToIso
    (HomologicalComplex.isColimitCoconeOfHasColimitEval F)
  change H.map (colimit.ι F j) ≫ H.map a.hom ≫ (exactColimitHomologyIso F n).hom = _
  rw [← Functor.map_comp_assoc]
  have h : colimit.ι F j ≫ a.hom = (HomologicalComplex.coconeOfHasColimitEval F).ι.app j :=
    (colimit.isColimit F).fac _ _
  rw [h]
  exact exactColimitHomologyIso_ι F n j

/-- For exact colimits the comparison is natural in maps of diagrams. -/
theorem colimitHomologyIso_naturality {F G : J ⥤ CochainComplex C ℤ}
    (α : F ⟶ G) (i : ℤ) :
    HomologicalComplex.homologyMap (colimMap α) i ≫ (colimitHomologyIso G i).hom =
      (colimitHomologyIso F i).hom ≫ colimMap
        (whiskerRight α (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)) := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  change H.map (colimMap α) ≫ (colimitHomologyIso G i).hom =
    (colimitHomologyIso F i).hom ≫ colimMap (whiskerRight α H)
  apply (cancel_epi (colimitHomologyIso F i).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply colimit.hom_ext
  intro j
  rw [← cancel_mono (colimitHomologyIso G i).inv]
  have hF : colimit.ι (F ⋙ H) j ≫ (colimitHomologyIso F i).inv = H.map (colimit.ι F j) := by
    rw [← colimitHomologyIso_ι F i j, assoc, Iso.hom_inv_id, comp_id]
    rfl
  have hG : colimit.ι (G ⋙ H) j ≫ (colimitHomologyIso G i).inv = H.map (colimit.ι G j) := by
    rw [← colimitHomologyIso_ι G i j, assoc, Iso.hom_inv_id, comp_id]
    rfl
  simp only [assoc, Iso.hom_inv_id, comp_id, hF, ι_colimMap_assoc]
  rw [← assoc, hF, ← H.map_comp, ι_colimMap]
  rw [hG]
  exact H.map_comp _ _

/-- An exact colimit sends objectwise quasi-isomorphisms of complexes
to a quasi-isomorphism. -/
theorem quasiIso_exactColimMap {F G : J ⥤ CochainComplex C ℤ}
    (α : F ⟶ G) (hα : ∀ j, QuasiIso (α.app j)) : QuasiIso (colimMap α) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  haveI hj (j : J) : IsIso ((whiskerRight α H).app j) :=
    (quasiIsoAt_iff_isIso_homologyMap (α.app j) i).mp ((hα j).quasiIsoAt i)
  letI : IsIso (whiskerRight α H) := NatIso.isIso_of_isIso_app _
  letI : IsIso (colimMap (whiskerRight α H)) := Functor.map_isIso colim _

  have h : HomologicalComplex.homologyMap (colimMap α) i =
      (colimitHomologyIso F i).hom ≫ colimMap (whiskerRight α H) ≫
        (colimitHomologyIso G i).inv := by
    rw [← cancel_mono (colimitHomologyIso G i).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
    exact colimitHomologyIso_naturality α i
  rw [h]
  infer_instance

/-- The comparison specializes to arbitrary small coproducts of
complexes of modules. -/
noncomputable def moduleCoproductHomologyIso
    {R : Type u} [Ring R] {I : Type u} (K : I → CochainComplex (ModuleCat R) ℤ) (i : ℤ) :
    (colimit (Discrete.functor K)).homology i ≅
      colimit (Discrete.functor K ⋙ HomologicalComplex.homologyFunctor
        (ModuleCat R) (ComplexShape.up ℤ) i) :=
  colimitHomologyIso (Discrete.functor K) i

/-- Filtered colimits of complexes of modules also commute with every
cohomology functor. This uses the AB5 instance, not the coproduct case. -/
noncomputable def moduleFilteredHomologyIso {R : Type u} [Ring R] {I : Type u}
    [SmallCategory I] [IsFiltered I] (K : I ⥤ CochainComplex (ModuleCat R) ℤ) (i : ℤ) :
    (colimit K).homology i ≅
      colimit (K ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i) :=
  colimitHomologyIso K i

end GLCFoundations
