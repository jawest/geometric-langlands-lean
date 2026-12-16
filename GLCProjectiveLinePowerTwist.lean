import GLCProjectiveLinePower

/-!
# Pullback of the two-chart twist under the power map

Compare the restrictions of the pulled-back sheaf on the two charts.
On the intersection, transport the chart comparison along the projection
squares and check it intertwines the actual transition isomorphisms.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCSchemeModuleScalar
set_option warningAsError true
set_option maxHeartbeats 700000

namespace GLC1.ProjectiveLine.Power
noncomputable section
universe u
open TwoChart Twist Equalizer

section
variable {X Y Z : Scheme.{u}}
local notation "O₁" A => SheafOfModules.unit (Scheme.ringCatSheaf A)

/-- Change the order of two pullbacks using a commuting scheme square. -/
def pullSquare {T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ T) (i : T ⟶ Z)
    (e : f ≫ g = h ≫ i) (M : Z.Modules) :
    (pull f).obj ((pull g).obj M) ≅ (pull h).obj ((pull i).obj M) :=
  (pullCompIso f g).app M ≪≫ eqToIso (congrArg (fun r => (pull r).obj M) e) ≪≫
    ((pullCompIso h i).app M).symm

private theorem unit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pull f).map (pullUnitIso g).hom ≫ (pullUnitIso f).hom =
      (pullCompIso f g).hom.app (O₁ Z) ≫ (pullUnitIso (f ≫ g)).hom := by
  apply (((schemeAdj g).comp (schemeAdj f)).homEquiv _ _).injective
  rw [pullCompIso_homEquiv]
  change (schemeAdj g).homEquiv _ _
    ((schemeAdj f).homEquiv _ _ ((pull f).map (pullUnitIso g).hom ≫ (pullUnitIso f).hom)) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullUnitIso_transpose, pullUnitIso_transpose, pullUnitIso_transpose]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change (toPushUnit f).val.app (op (g ⁻¹ᵁ U)) ((toPushUnit g).val.app (op U) s) =
    (toPushUnit (f ≫ g)).val.app (op U) s
  rw [toPushUnit_app, toPushUnit_app, toPushUnit_app]
  rfl

private theorem trivial_comp {R : Type u} [CommRing R] (f : X ⟶ Y)
    (g : Y ⟶ Spec (.of R)) :
    (pull f).map (trivial g).hom ≫ (pullUnitIso f).hom =
      (pullCompIso f g).hom.app _ ≫ (trivial (f ≫ g)).hom := by
  let e := GLCAffineTildeUnit.frameIso (M := ModuleCat.of R R) (LinearEquiv.refl R R)
  change (pull f).map ((pull g).map e.hom ≫ (pullUnitIso g).hom) ≫ (pullUnitIso f).hom =
    _ ≫ (pull (f ≫ g)).map e.hom ≫ (pullUnitIso (f ≫ g)).hom
  rw [Functor.map_comp, Category.assoc, unit_comp, ← Category.assoc, ← Category.assoc,
    ← NatTrans.naturality]
  rfl

private theorem square_frames {R : Type u} [CommRing R] (f : X ⟶ Y)
    (g : Y ⟶ Spec (.of R)) (h : X ⟶ Z) (i : Z ⟶ Spec (.of R)) (e : f ≫ g = h ≫ i) :
    (pullSquare f g h i e _).hom ≫ (pull h).map (trivial i).hom ≫ (pullUnitIso h).hom =
      (pull f).map (trivial g).hom ≫ (pullUnitIso f).hom := by
  rw [trivial_comp, trivial_comp]
  have a (x y : X ⟶ Spec (.of R)) (he : x = y) :
      eqToHom (congrArg (fun r => (pull r).obj (ModuleCat.tilde (ModuleCat.of R R))) he) ≫
        (trivial y).hom = (trivial x).hom := by subst y; rw [eqToHom_refl, Category.id_comp]
  simp only [pullSquare, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    Iso.app_hom, Iso.app_inv, Iso.inv_hom_id_app_assoc]
  exact congrArg (fun t => (pullCompIso f g).hom.app (ModuleCat.tilde (ModuleCat.of R R)) ≫ t)
    (a (f ≫ g) (h ≫ i) e)

end

variable (k : Type u) [Field k] (p : ℕ)

def lineComparison : (pull (chart k p)).obj (chartLine k) ≅ chartLine k :=
  trivial (chart k p) ≪≫
    (GLCAffineTildeUnit.frameIso (M := ModuleCat.of k[X] k[X]) (LinearEquiv.refl k[X] k[X])).symm

def overlapComparison (i : Side.{u}) :
    (pull (overlap k p)).obj (restricted k i) ≅ restricted k i :=
  pullSquare (overlap k p) (projection k i) (projection k i) (chart k p)
      (overlap_projection k p i) (chartLine k) ≪≫
    (pull (projection k i)).mapIso (lineComparison k p)

/-- These are the restrictions of the affine comparison in the actual
projection squares. In unit frames they are the pullback unit isomorphism. -/
theorem overlap_frame (i : Side.{u}) :
    (overlapComparison k p i).hom ≫ (trivial (projection k i)).hom =
      (pull (overlap k p)).map (trivial (projection k i)).hom ≫ (pullUnitIso (overlap k p)).hom := by
  let e := GLCAffineTildeUnit.frameIso (M := ModuleCat.of k[X] k[X]) (LinearEquiv.refl k[X] k[X])
  rw [← square_frames _ _ _ _ (overlap_projection k p i)]
  change (_ ≫ (pull (projection k i)).map ((trivial (chart k p)).hom ≫ e.inv)) ≫
    (pull (projection k i)).map e.hom ≫ (pullUnitIso (projection k i)).hom = _
  rw [Category.assoc, ← Category.assoc _ _ (pullUnitIso _).hom, ← Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end GLC1.ProjectiveLine.Power
