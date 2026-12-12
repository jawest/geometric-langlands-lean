import GLCFreeSourceGenerator
import GLCDerivedCoproduct
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# A compact generator of the ordinary derived category of modules

Cohomology preserves small coproducts after ordinary localization.
The additive representable functor of the free rank-one module in
degree zero is naturally isomorphic to the underlying additive group
of degree-zero cohomology. In particular it preserves coproducts.

This is ordinary triangulated compactness, not a stable Ind theorem.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true

universe u

namespace GLCFoundations

section Cohomology

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
variable {I : Type*} [HasCoproductsOfShape I C] [HasExactColimitsOfShape (Discrete I) C]

local notation "Q" => DerivedCategory.Q (C := C)

/-- When the coefficient coproducts are exact, ordinary derived
cohomology preserves coproducts of that shape. -/
theorem derivedHomology_preservesCoproducts (n : ℤ) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.homologyFunctor C n) := by
  constructor
  intro F
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let G : I → CochainComplex C ℤ := fun j => (Q).objPreimage (F.obj (Discrete.mk j))
  let H := DerivedCategory.homologyFunctor C n
  let Hc := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let e := DerivedCategory.homologyFunctorFactors C n
  let T := Discrete.functor ((Q).obj ∘ G)
  let S := Discrete.functor G ⋙ Hc
  let β : T ⋙ H ≅ S := Discrete.natIso (fun j => e.app (G j.as))
  let z : H.obj ((Q).obj (∐ G)) ≅ colimit S :=
    e.app (∐ G) ≪≫ colimitHomologyIso (Discrete.functor G) n
  letI : PreservesColimit T H :=
    preservesColimit_of_preserves_colimit_cocone (localizedCoproductIsColimit G) (by
      refine IsColimit.ofIsoColimit
        ((IsColimit.precomposeHomEquiv β _).symm (colimit.isColimit S))
        (Cocones.ext z.symm ?_)
      rintro ⟨j⟩
      apply (cancel_mono z.hom).mp
      rw [assoc]
      simp only [Cocones.precompose, NatTrans.comp_app, β, Discrete.natIso_hom_app,
        Iso.symm_hom, Functor.mapCocone_ι_app, Cofan.mk_ι_app, assoc]
      change (e.app (G j)).hom ≫ colimit.ι S (Discrete.mk j) ≫ z.inv ≫ z.hom =
        H.map ((Q).map (Sigma.ι G j)) ≫ z.hom
      rw [Iso.inv_hom_id, comp_id]
      have h := e.hom.naturality (Sigma.ι G j)
      change H.map ((Q).map (Sigma.ι G j)) ≫ (e.app (∐ G)).hom =
        (e.app (G j)).hom ≫ Hc.map (Sigma.ι G j) at h
      change _ = H.map ((Q).map (Sigma.ι G j)) ≫
        (e.app (∐ G)).hom ≫ (colimitHomologyIso (Discrete.functor G) n).hom
      rw [← assoc (H.map _) (e.app _).hom, h, assoc]
      exact congrArg (fun a => (e.app (G j)).hom ≫ a)
        (colimitHomologyIso_ι (Discrete.functor G) n (Discrete.mk j)).symm)
  exact preservesColimit_of_iso_diagram H (Discrete.natIso (F := T) (G := F) fun j =>
    (Q).objObjPreimageIso (F.obj j))

end Cohomology

variable (R : Type u) [CommRing R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

local notation "D" => DerivedCategory (ModuleCat R)
local notation "Q" => DerivedCategory.Q (C := ModuleCat R)

private noncomputable abbrev hZero := DerivedCategory.homologyFunctor (ModuleCat R) 0
private noncomputable abbrev hFactors := DerivedCategory.homologyFunctorFactors (ModuleCat R) 0

/-- The additive representable of the localized free degree-zero module. -/
noncomputable abbrev freeDerivedCoyoneda : D ⥤ AddCommGrp :=
  preadditiveCoyoneda.obj (Opposite.op ((Q).obj (unitComplex R)))

private noncomputable def abstractEval {X : D} (f : (Q).obj (unitComplex R) ⟶ X) :
    (hZero R).obj X :=
  ((hZero R).map f).hom
    (((hFactors R).app (unitComplex R)).inv.hom (freeH0Generator R))

private theorem abstractEval_comp {X Y : D} (f : (Q).obj (unitComplex R) ⟶ X) (g : X ⟶ Y) :
    abstractEval R (f ≫ g) = ((hZero R).map g).hom (abstractEval R f) := by
  unfold abstractEval
  rw [Functor.map_comp]
  rfl

private theorem abstractEval_add_presented {G : CochainComplex (ModuleCat R) ℤ}
    (f g : (Q).obj (unitComplex R) ⟶ (Q).obj G) :
    abstractEval R (f + g) = abstractEval R f + abstractEval R g := by
  apply ((hFactors R).app G).toLinearEquiv.injective
  change freeDerivedHomAddEquiv R (f + g) =
    ((hFactors R).app G).hom.hom (abstractEval R f + abstractEval R g)
  rw [map_add, map_add]
  rfl

private theorem abstractEval_add {X : D} (f g : (Q).obj (unitComplex R) ⟶ X) :
    abstractEval R (f + g) = abstractEval R f + abstractEval R g := by
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ))
  let e := (Q).objObjPreimageIso X
  apply (asIso ((hZero R).map e.inv)).toLinearEquiv.injective
  change ((hZero R).map e.inv).hom (abstractEval R (f + g)) =
    ((hZero R).map e.inv).hom (abstractEval R f + abstractEval R g)
  simp only [map_add, ← abstractEval_comp, Preadditive.add_comp]
  exact abstractEval_add_presented R _ _

private theorem abstractEval_bijective (X : D) :
    Function.Bijective (abstractEval R (X := X)) := by
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ))
  let e := (Q).objObjPreimageIso X
  let a := (Iso.refl ((Q).obj (unitComplex R))).homCongr e.symm
  let b := ((hZero R).mapIso e).symm.toLinearEquiv.toEquiv
  let c := ((hFactors R).app ((Q).objPreimage X)).symm.toLinearEquiv.toEquiv
  have h : b ∘ abstractEval R (X := X) =
      c ∘ freeDerivedHomEquiv R ∘ a := by
    funext f
    change ((hZero R).map e.inv).hom (abstractEval R f) =
      (((hFactors R).app ((Q).objPreimage X)).hom ≫
        ((hFactors R).app ((Q).objPreimage X)).inv).hom
          (abstractEval R (𝟙 _ ≫ f ≫ e.inv))
    rw [Iso.hom_inv_id, id_comp, abstractEval_comp]
    rfl
  exact b.bijective.of_comp_iff' _ |>.mp (h ▸ c.bijective.comp
    ((freeDerivedHomEquiv R).bijective.comp a.bijective))


/-- The free module represents degree-zero cohomology, as a functor
to additive groups, on all ordinary derived objects. -/
noncomputable def freeDerivedCoyonedaIso :
    freeDerivedCoyoneda R ≅ hZero R ⋙ forget₂ (ModuleCat R) AddCommGrp :=
  NatIso.ofComponents (fun X => by
    let e := Equiv.ofBijective (abstractEval R (X := X)) (abstractEval_bijective R X)
    exact ({ e with map_add' := abstractEval_add R } : (_ ≃+ _)).toAddCommGrpIso) (by
    intro X Y f
    ext g
    exact abstractEval_comp R g f)

/-- The usual coproduct criterion for compactness of the free rank-one
module in the ordinary triangulated derived category. -/
theorem freeDerivedCoyoneda_preservesCoproducts (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (freeDerivedCoyoneda R) := by
  letI : PreservesColimitsOfShape (Discrete I) (hZero R) :=
    derivedHomology_preservesCoproducts 0
  exact preservesColimitsOfShape_of_natIso (freeDerivedCoyonedaIso R).symm

end GLCFoundations
