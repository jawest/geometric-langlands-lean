import GLCFreeSourceHomotopy
import GLCMappingUnitHomology
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Derived morphisms out of the degree-zero free module

Evaluation on the canonical generator computes morphisms from the
free rank-one module in the ordinary derived category. The argument
uses target fractions and the cohomology calculation modulo homotopy.
-/

open CategoryTheory
open CategoryTheory.Category
open CochainComplex.HomComplex
set_option warningAsError true

namespace GLCFoundations

variable (R : Type*) [CommRing R]

private noncomputable abbrev unitCycle :
    ModuleCat.of R R ⟶ (unitComplex R).cycles 0 :=
  (HomologicalComplex.singleObjCyclesSelfIso _ 0 (ModuleCat.of R R)).inv

/-- The image of one in the cohomology of the degree-zero free complex. -/
noncomputable def freeH0Generator : (unitComplex R).homology 0 :=
  ((unitCycle R) ≫ (unitComplex R).homologyπ 0).hom 1

variable {G H : CochainComplex (ModuleCat R) ℤ}

private theorem cycleProjection (f : unitComplex R ⟶ G) :
    (freeMapHomologyIso R).hom.hom
        ((HomologicalComplex.homologyMap f 0).hom (freeH0Generator R)) =
      freeMapClass R f := by
  let S := freeMapShort R G
  let hp : (ComplexShape.up ℤ).prev 0 = -1 :=
    ComplexShape.prev_eq' _ (by decide : (ComplexShape.up ℤ).Rel (-1) 0)
  let hn : (ComplexShape.up ℤ).next 0 = 1 :=
    ComplexShape.next_eq' _ (by decide : (ComplexShape.up ℤ).Rel 0 1)
  let m := unitCycle R ≫ HomologicalComplex.cyclesMap f 0 ≫
    (G.cyclesIsoSc' (-1) 0 1 hp hn).hom ≫ S.moduleCatCyclesIso.hom
  have he : m.hom 1 = freeMapCycleEquiv R f := by
    apply Subtype.ext
    change (m ≫ ModuleCat.ofHom (LinearMap.ker S.g.hom).subtype).hom 1 =
      evalFreeMap R f
    have hcomp : m ≫ ModuleCat.ofHom (LinearMap.ker S.g.hom).subtype =
        (HomologicalComplex.singleObjXSelf _ 0 (ModuleCat.of R R)).inv ≫ f.f 0 := by
      simp only [m, assoc, ShortComplex.moduleCatCyclesIso_hom_subtype,
        S, freeMapShort, HomologicalComplex.cyclesIsoSc'_hom_iCycles, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
    rw [hcomp]
    rfl
  have hcomp : unitCycle R ≫ (unitComplex R).homologyπ 0 ≫
        HomologicalComplex.homologyMap f 0 ≫ (freeMapHomologyIso R).hom =
      m ≫ S.moduleCatHomologyπ := by
    simp only [freeMapHomologyIso, Iso.trans_hom, m, assoc,
      HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
    rfl
  have hv := congrArg (fun (u : ModuleCat.of R R ⟶ S.moduleCatHomology) => u.hom 1) hcomp
  change _ = S.moduleCatHomologyπ.hom (m.hom 1) at hv
  rw [he] at hv
  exact hv

/-- The homotopy comparison of a presented map is its map on
cohomology evaluated at the generator. -/
theorem freeHomotopyEquiv_homologyMap (f : unitComplex R ⟶ G) :
    freeHomotopyEquiv R ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) =
      (HomologicalComplex.homologyMap f 0).hom (freeH0Generator R) := by
  rw [freeHomotopyEquiv_map]
  apply (freeMapHomologyIso R).toLinearEquiv.injective
  change ((freeMapHomologyIso R).inv ≫ (freeMapHomologyIso R).hom).hom (freeMapClass R f) =
    (freeMapHomologyIso R).hom.hom ((HomologicalComplex.homologyMap f 0).hom (freeH0Generator R))
  rw [Iso.inv_hom_id, cycleProjection]
  rfl


variable [HasDerivedCategory (ModuleCat R)]

private noncomputable abbrev H0 := DerivedCategory.homologyFunctor (ModuleCat R) 0
private noncomputable abbrev evalH0 (G : CochainComplex (ModuleCat R) ℤ) :
    (H0 R).obj (DerivedCategory.Q.obj G) ≅ G.homology 0 :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat R) 0).app G

/-- Evaluate a derived morphism on the canonical generator in cohomology. -/
noncomputable def evalFreeDerived
    (f : DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G) : G.homology 0 :=
  (evalH0 R G).hom.hom
    (((H0 R).map f).hom ((evalH0 R (unitComplex R)).inv.hom (freeH0Generator R)))

theorem evalFreeDerived_map (f : unitComplex R ⟶ G) :
    evalFreeDerived R (DerivedCategory.Q.map f) =
      freeHomotopyEquiv R ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) := by
  rw [freeHomotopyEquiv_homologyMap]
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat R) 0
  have hn := e.hom.naturality f
  change (H0 R).map (DerivedCategory.Q.map f) ≫ (evalH0 R G).hom =
    (evalH0 R (unitComplex R)).hom ≫ HomologicalComplex.homologyMap f 0 at hn
  change ((evalH0 R (unitComplex R)).inv ≫
    ((H0 R).map (DerivedCategory.Q.map f) ≫ (evalH0 R G).hom)).hom (freeH0Generator R) = _
  rw [hn, Iso.inv_hom_id_assoc]

private abbrev freeQh := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)

private theorem freeDerived_map_eq_of_homotopy (f g : unitComplex R ⟶ G) (h : Homotopy f g) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g := by
  let e := DerivedCategory.quotientCompQhIso (ModuleCat R)
  have hq : (freeQh R).map f = (freeQh R).map g := HomotopyCategory.eq_of_homotopy f g h
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  change DerivedCategory.Qh.map ((freeQh R).map f) ≫ e.hom.app G =
    e.hom.app (unitComplex R) ≫ DerivedCategory.Q.map f at hf
  change DerivedCategory.Qh.map ((freeQh R).map g) ≫ e.hom.app G =
    e.hom.app (unitComplex R) ≫ DerivedCategory.Q.map g at hg
  rw [hq, hg] at hf
  exact (cancel_epi (e.hom.app (unitComplex R))).mp hf.symm

/-- Every derived morphism from the free source has a chain-map
representative. In a left fraction, lift the class across the target
quasi-isomorphism, then cancel the denominator using homotopy. -/
theorem freeDerived_map_surjective :
    Function.Surjective (fun f : unitComplex R ⟶ G => DerivedCategory.Q.map f) := by
  intro α
  obtain ⟨J, g, s, hs, hα⟩ := DerivedCategory.left_fac α
  haveI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) s).mp hs
  letI : IsIso (HomologicalComplex.homologyMap s 0) :=
    (quasiIsoAt_iff_isIso_homologyMap s 0).mp inferInstance
  let e := (asIso (HomologicalComplex.homologyMap s 0)).toLinearEquiv
  let a := (HomologicalComplex.homologyMap g 0).hom (freeH0Generator R)
  obtain ⟨b, hb⟩ := (freeHomotopyEquiv R (G := G)).surjective (e.symm a)
  obtain ⟨f, hf⟩ := (freeQh R).map_surjective b
  rw [← hf, freeHomotopyEquiv_homologyMap] at hb
  have hh : (freeQh R).map (f ≫ s) = (freeQh R).map g := by
    apply (freeHomotopyEquiv R).injective
    rw [freeHomotopyEquiv_homologyMap, freeHomotopyEquiv_homologyMap,
      HomologicalComplex.homologyMap_comp]
    change e ((HomologicalComplex.homologyMap f 0).hom (freeH0Generator R)) = a
    rw [hb, e.apply_symm_apply]
  have hcomp := freeDerived_map_eq_of_homotopy R _ _ (HomotopyCategory.homotopyOfEq _ _ hh)
  refine ⟨f, ?_⟩
  rw [hα, ← hcomp, Functor.map_comp, assoc, IsIso.hom_inv_id, comp_id]

/-- Derived morphisms out of the free degree-zero module are the
degree-zero cohomology elements of the target. -/
noncomputable def freeDerivedHomEquiv :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G) ≃ G.homology 0 := by
  apply Equiv.ofBijective (evalFreeDerived R)
  constructor
  · intro α β h
    obtain ⟨f, rfl⟩ := freeDerived_map_surjective R α
    obtain ⟨g, rfl⟩ := freeDerived_map_surjective R β
    rw [evalFreeDerived_map, evalFreeDerived_map] at h
    exact freeDerived_map_eq_of_homotopy R f g
      (HomotopyCategory.homotopyOfEq f g ((freeHomotopyEquiv R).injective h))
  · intro x
    obtain ⟨b, hb⟩ := (freeHomotopyEquiv R (G := G)).surjective x
    obtain ⟨f, rfl⟩ := (freeQh R).map_surjective b
    exact ⟨DerivedCategory.Q.map f, (evalFreeDerived_map R f).trans hb⟩

/-- Evaluation is natural even for morphisms of presented targets
which are not themselves images of chain maps. -/
theorem evalFreeDerived_comp
    (f : DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G)
    (g : DerivedCategory.Q.obj G ⟶ DerivedCategory.Q.obj H) :
    evalFreeDerived R (f ≫ g) =
      ((evalH0 R G).inv ≫ (H0 R).map g ≫ (evalH0 R H).hom).hom
        (evalFreeDerived R f) := by
  unfold evalFreeDerived
  rw [Functor.map_comp]
  let t := (evalH0 R (unitComplex R)).inv.hom (freeH0Generator R)
  change (((H0 R).map f ≫ (H0 R).map g) ≫ (evalH0 R H).hom).hom t =
    (((H0 R).map f ≫ (evalH0 R G).hom) ≫
      (evalH0 R G).inv ≫ (H0 R).map g ≫ (evalH0 R H).hom).hom t
  simp only [assoc, Iso.hom_inv_id_assoc]

/-- The degree-zero comparison respects addition of derived morphisms. -/
noncomputable def freeDerivedHomAddEquiv :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G) ≃+ G.homology 0 :=
  { freeDerivedHomEquiv R with
    map_add' := by
      intro α β
      obtain ⟨f, rfl⟩ := freeDerived_map_surjective R α
      obtain ⟨g, rfl⟩ := freeDerived_map_surjective R β
      change evalFreeDerived R (DerivedCategory.Q.map f + DerivedCategory.Q.map g) =
        evalFreeDerived R (DerivedCategory.Q.map f) + evalFreeDerived R (DerivedCategory.Q.map g)
      rw [← Functor.map_add, evalFreeDerived_map, evalFreeDerived_map, evalFreeDerived_map,
        Functor.map_add]
      exact map_add (freeHomotopyLinearEquiv R) _ _ }

/-- The degree-zero cohomology of the actual free-source mapping
complex computes degree-zero ordinary derived morphisms. -/
noncomputable def freeDerivedHomMappingAddEquiv :
    (DerivedCategory.Q.obj (unitComplex R) ⟶ DerivedCategory.Q.obj G) ≃+
      (linearHomComplex R (unitComplex R) G).homology 0 :=
  (freeDerivedHomAddEquiv R).trans
    ((mappingUnitHomologyNatIso R 0).app G).symm.toLinearEquiv.toAddEquiv

end GLCFoundations
