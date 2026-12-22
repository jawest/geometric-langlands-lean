import GLCCosimplicialAcyclicComplexTotal
import GLCCosimplicialTotalLocalization

open CategoryTheory GLCFirstQuadrantBottom GLCCosimplicialAcyclicComplexTotal
open CategoryTheory.Limits
open GLCCosimplicialPointwiseTotal GLCCosimplicialTotalLocalization
open GLCCosimplicialResolutionLimitComparison

noncomputable section
universe u
namespace GLCCosimplicialAcyclicReplacement
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
local instance : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} R) :=
  GLCSimplexCofreeCochains.enoughInjectives (A := R)

abbrev LimAcyclic (Y : Inputs R) : Prop :=
  ∀ q p, IsZero (((cosimplicialLim (R := R)).rightDerived (p+1)).obj (Y.X q))

/-- Any provided pointwise quasi-isomorphic, termwise limit-acyclic
replacement computes the same ordinary localized total via its degreewise limit. -/
def replacementIso {X Y : Inputs R} (f : X ⟶ Y) (hf : pointwiseQis R f) (hy : LimAcyclic Y) :
    (targetQis R).Q.obj (cofaceTotal X) ≅ (targetQis R).Q.obj (degreewiseLimit Y) :=
  Localization.isoOfHom (targetQis R).Q (targetQis R) _ (totalMap_quasiIso f hf) ≪≫
    (Localization.isoOfHom (targetQis R).Q (targetQis R) _ (limit_to_total_of_acyclic Y hy)).symm

@[reassoc]
theorem replacement_post {X Y : Inputs R} (f : X ⟶ Y) (hf : pointwiseQis R f) (hy : LimAcyclic Y) :
    (replacementIso f hf hy).hom ≫ (targetQis R).Q.map (bottomMap (bottom Y)) =
      (targetQis R).Q.map (totalMap f) := by
  change _ ≫ (Localization.isoOfHom (targetQis R).Q (targetQis R) _
    (limit_to_total_of_acyclic Y hy)).hom = _
  simp [replacementIso, Localization.isoOfHom_hom]

/-- A refinement of limit-acyclic replacements respects the actual
comparison in the target localization. No replacement is chosen here. -/
theorem replacement_refinement {X Y Z : Inputs R} (f : X ⟶ Y) (f' : X ⟶ Z) (g : Y ⟶ Z)
    (comm : f ≫ g = f') (hf : pointwiseQis R f) (hf' : pointwiseQis R f')
    (hy : LimAcyclic Y) (hz : LimAcyclic Z) :
    (replacementIso f hf hy).hom ≫ (targetQis R).Q.map
      (((cosimplicialLim (R := R)).mapHomologicalComplex up).map g) =
      (replacementIso f' hf' hz).hom := by
  haveI : IsIso ((targetQis R).Q.map (bottomMap (bottom Z))) :=
    Localization.inverts (targetQis R).Q (targetQis R) _ (limit_to_total_of_acyclic Z hz)
  apply (cancel_mono ((targetQis R).Q.map (bottomMap (bottom Z)))).mp
  rw [Category.assoc, replacement_post, ← Functor.map_comp,
    ← limit_to_total_natural Y g, Functor.map_comp, ← Category.assoc, replacement_post,
    ← Functor.map_comp]
  have hcomp : totalMap f ≫ totalMap g = totalMap f' := by
    change (totalFunctor R).map f ≫ (totalFunctor R).map g = (totalFunctor R).map f'
    rw [← Functor.map_comp,comm]
  rw [hcomp]

end GLCCosimplicialAcyclicReplacement
