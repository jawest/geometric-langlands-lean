import GLCProjectiveSourcePush
import GLCProjectiveZeroUnit
import GLCProjectiveStandardConnection

/-! Derived global sections are invariant under homeomorphic direct image.
The comparison uses the pushed bounded-below injective resolution and preserves
the actual localization unit. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.CechHomeomorph
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open TopologicalSpace Cohomology Cartier.RGamma Cartier.Original DerivedCategory
attribute [local instance] HasDerivedCategory.standard Cohomology.enough
variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Taking sections after direct image is the same as taking sections on the
source: the inverse image of the terminal open is the terminal open. -/
def globalIso (K : CochainComplex (Ab X) ℤ) :
    (gamma Y).obj ((onComplex f).obj K) ≅ (gamma X).obj K :=
  Iso.refl _

theorem global_natural {K L : CochainComplex (Ab X) ℤ} (a : K ⟶ L) :
    (gamma Y).map ((onComplex f).map a) ≫ (globalIso f L).hom =
      (globalIso f K).hom ≫ (gamma X).map a := by
  simp [globalIso]
  rfl

variable (h : IsHomeomorph f)
variable {K L : CochainComplex (Ab X) ℤ} [L.IsStrictlyGE 0]
variable (a : K ⟶ L) (good : Good L)

def pushedInjectives : CochainComplex (Ab Y) ℤ := (onComplex f).obj (injectives L)

omit [L.IsStrictlyGE 0] in
theorem pushed_bound : (pushedInjectives f (L := L)).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  letI := nonnegative L
  exact (direct f).map_isZero ((injectives L).isZero_of_isStrictlyGE 0 i hi)

include h in
omit [L.IsStrictlyGE 0] in
theorem pushed_injective (i : ℤ) : Injective ((pushedInjectives f (L := L)).X i) := by
  letI := direct_equiv f h
  exact ((direct f).asEquivalence.map_injective_iff _).2 (term_injective L i)

def pushedUnit : (onComplex f).obj K ⟶ pushedInjectives f (L := L) :=
  (onComplex f).map (a ≫ unit L)

include h in
theorem pushed_quasi (ha : QuasiIso a) : QuasiIso (pushedUnit f a) := by
  letI := ha
  letI := unit_quasi L
  exact exact_push f h (a ≫ unit L)

/-- Comparison from the global sections of the pushed injective model to
the global sections of the original acyclic replacement. -/
def compare : (value Y).obj (pushedInjectives f (L := L)) ≅ (value X).obj L :=
  Q.mapIso (globalIso f (injectives L)) ≪≫ (sectionComparison L good).symm

def transported : Cocone (diagram ((onComplex f).obj K)) := by
  letI := pushed_bound f (L := L)
  exact (point (value Y) value_homotopy (pushed_injective f h (L := L))
    (pushedUnit f a)).extend (compare f good).hom

def transportedColimit (ha : QuasiIso a) : IsColimit (transported f h a good) := by
  letI := pushed_bound f (L := L)
  letI := pushed_quasi f h a ha
  exact IsColimit.extendIso (compare f good).hom
    (universal (value Y) value_homotopy (pushed_injective f h (L := L))
      (pushedUnit f a))

theorem transported_unit :
    (transported f h a good).ι.app (CostructuredArrow.mk (𝟙
      (Q.obj ((onComplex f).obj K)))) =
      Q.map (globalIso f K).hom ≫ (value X).map a := by
  letI := pushed_bound f (L := L)
  change (point (value Y) value_homotopy (pushed_injective f h (L := L))
    (pushedUnit f a)).ι.app (CostructuredArrow.mk (𝟙
      (Q.obj ((onComplex f).obj K)))) ≫ (compare f good).hom = _
  rw [point_unit]
  change Q.map ((gamma Y).map ((onComplex f).map (a ≫ unit L))) ≫
      (Q.map (globalIso f (injectives L)).hom ≫ (sectionComparison L good).inv) = _
  rw [← Category.assoc, ← Q.map_comp, global_natural, Q.map_comp, Category.assoc,
    (gamma X).map_comp, Q.map_comp]
  simp only [Category.assoc]
  change Q.map (globalIso f K).hom ≫ (value X).map a ≫
      (sectionComparison L good).hom ≫ (sectionComparison L good).inv = _
  simp

end
end GLC1.ProjectiveLine.CechHomeomorph

namespace GLC1.ProjectiveLine.CechHomeomorph
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TwoChart
open Cartier.RGamma Cartier.Original Cartier.Augmentation DerivedCategory
attribute [local instance] HasDerivedCategory.standard Cohomology.enough
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "P" => Standard.ProjLine k
set_option quotPrecheck false
local notation "f" => (Standard.comparison k).hom.base
attribute [local instance] RegularDR.bound

theorem proj_homeomorph : IsHomeomorph f :=
  (Scheme.homeoOfIso (Standard.comparison k)).isHomeomorph

/-- The direct image of the already resolved signed two-chart complex on the
actual standard Proj, as a complex of abelian sheaves. -/
def onProj := (onComplex f).obj (RegularDR.original k)

def projPoint : Cocone (diagram (onProj k)) :=
  (transported f (proj_homeomorph k) (RegularDR.augment k) (RegularDR.replacement_good k)).extend
    (Q.map (RegularDR.readout k))

def projColimit : IsColimit (projPoint k) := by
  haveI : IsIso (Q.map (RegularDR.readout k)) := by
    rw [RegularDR.readout, Q.map_comp]
    infer_instance
  exact IsColimit.extendIso (Q.map (RegularDR.readout k))
    (transportedColimit f (proj_homeomorph k) (RegularDR.augment k)
      (RegularDR.replacement_good k) (RegularDR.augment_quasi k))

theorem proj_unit :
    (projPoint k).ι.app (CostructuredArrow.mk (𝟙 (Q.obj (onProj k)))) =
      Q.map ((globalIso f (RegularDR.original k)).hom ≫
        (gamma (Z).carrier).map (RegularDR.augment k) ≫ RegularDR.readout k) := by
  change (transported f (proj_homeomorph k) (RegularDR.augment k)
    (RegularDR.replacement_good k)).ι.app (CostructuredArrow.mk (𝟙
      (Q.obj ((onComplex f).obj (RegularDR.original k))))) ≫ Q.map (RegularDR.readout k) = _
  rw [transported_unit f (proj_homeomorph k) (RegularDR.augment k) (RegularDR.replacement_good k),
    Q.map_comp, Q.map_comp, Category.assoc]
  rfl

def projReadout : (gamma (P).carrier).obj ((onComplex f).obj (RegularDR.replacement k)) ⟶
    window ((Rigid.modes k).map (forgetK k)) :=
  (globalIso f (RegularDR.replacement k)).hom ≫ RegularDR.readout k

def projLog : ((gamma (P).carrier).obj ((onComplex f).obj (RegularDR.replacement k))).X 2 :=
  (globalIso f (RegularDR.replacement k)).inv.f 2 (RegularDR.resolvedLog k)

theorem proj_trace : (projReadout k).f 2 (projLog k) = (1 : k) :=
  RegularDR.resolved_trace k

theorem proj_log_ne : projLog k ≠ 0 := by
  intro e
  have q := proj_trace k
  rw [e, map_zero] at q
  change (0 : k) = (1 : k) at q
  exact zero_ne_one q

theorem proj_hasRGamma :
    Functor.HasPointwiseLeftKanExtensionAt Q (value (P).carrier) (Q.obj (onProj k)) :=
  ⟨⟨⟨_, projColimit k⟩⟩⟩

end
end GLC1.ProjectiveLine.CechHomeomorph
