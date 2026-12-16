import GLCProjectiveLineCech
import GLCProjectiveLineBase
import GLCProjectiveLineCharts

/-!
# Comparing the two-chart Čech difference on sections

Use the two pushforwards and the transition from the equalizer presentation
of the twist sheaf. The chart isomorphisms identify the actual transition
on the intersection with that of the presentation (Charts.transition).
All section spaces use the scalar action from the glued structure morphism.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial
set_option warningAsError true
set_option maxHeartbeats 650000

namespace GLC1.ProjectiveLine.Cech
noncomputable section
universe u
open TwoChart Twist Equalizer Sections

variable (k : Type u) [Field k] (z : ℤ)
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)

abbrev Chart (i : Side.{u}) := (chartPush k i).val.obj (op ⊤)
abbrev Intersection := (overlapPush k).val.obj (op ⊤)

scoped instance chartModule (i : Side.{u}) : Module k (Chart k i) :=
  Module.compHom (Chart k i) (baseScalars k)

scoped instance intersectionModule : Module k (Intersection k) :=
  Module.compHom (Intersection k) (baseScalars k)

/-- Evaluate both restriction maps of the equalizer on global sections of
the pushforwards. The second includes the infinity-to-zero transition. -/
def sectionDifference :
    (Chart k Side.zero × Chart k Side.infinity) →ₗ[k] Intersection k where
  toFun s := (fromZero k).val.app (op ⊤) s.1 - (fromInfinity k z).val.app (op ⊤) s.2
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' a s := by
    let c : (model k).ringCatSheaf.val.obj (op ⊤) := baseScalars k a
    exact (congrArg₂ (· - ·)
      (map_smul ((fromZero k).val.app (op ⊤)).hom c s.1)
      (map_smul ((fromInfinity k z).val.app (op ⊤)).hom c s.2)).trans (smul_sub c _ _).symm

/-- Write the actual difference using the transition between the two
trivializations of the equalizer sheaf. -/
theorem sectionDifference_polynomial (p q : k[X]) :
    sectionDifference k z (polynomial k Side.zero p, polynomial k Side.infinity q) =
      numerator (projection k Side.zero) p -
        ((Charts.infinityOverlap k z).inv ≫ (Charts.zeroOverlap k z).hom).val.app (op ⊤)
          (numerator (projection k Side.infinity) q) := by
  rw [Charts.transition]
  exact congrArg₂ (· - ·) (fromZero_polynomial k p) (fromInfinity_polynomial k z q)

private theorem coeff_base (a : k) :
    coeff k ((inclusion k).appTop (baseScalars k a)) = LaurentPolynomial.C a := by
  have h : (chartMap k Side.zero).appTop (baseScalars k a) =
      (Scheme.ΓSpecIso (.of k[X])).inv (C a) := by
    rw [← chartScalar_base k Side.zero a]
    exact ((Scheme.ΓSpecIso (.of k[X])).hom_inv_id_apply _).symm
  rw [inclusion, Scheme.comp_appTop, CommRingCat.comp_apply, h]
  exact (first_polynomial k (C a)).trans (toLaurent_C a)

/-- Read an arbitrary overlap section in the zero-chart frame. -/
def overlapCoordinate : Intersection k ≃ₗ[k] LaurentPolynomial k where
  toFun x := coeff k (inFrame k Side.zero ⊤ x)
  invFun f := (trivial (projection k Side.zero)).inv.val.app (op ⊤) ((coeff k).symm f)
  left_inv x := by
    dsimp only
    rw [RingEquiv.symm_apply_apply]
    let e := trivial (projection k Side.zero)
    exact congrArg (fun g : restricted k Side.zero ⟶ restricted k Side.zero =>
      g.val.app (op ⊤) x) e.hom_inv_id
  right_inv f := by
    let e := trivial (projection k Side.zero)
    have h := congrArg (fun g : SheafOfModules.unit (W₀).ringCatSheaf ⟶
      SheafOfModules.unit (W₀).ringCatSheaf =>
        g.val.app (op ⊤) ((coeff k).symm f)) e.inv_hom_id
    exact (congrArg (fun s : Γ(W₀, ⊤) => coeff k s) h).trans ((coeff k).apply_symm_apply f)
  map_add' x y := by rw [inFrame, map_add, map_add]; rfl
  map_smul' a x := by
    have h : inFrame k Side.zero ⊤ (a • x) =
        (inclusion k).appTop (baseScalars k a) * inFrame k Side.zero ⊤ x := by
      let c : (W₀).ringCatSheaf.val.obj (op ⊤) := (inclusion k).appTop (baseScalars k a)
      let y : (restricted k Side.zero).val.obj (op ⊤) := x
      exact map_smul ((trivial (projection k Side.zero)).hom.val.app (op ⊤)).hom c y
    rw [h, map_mul, coeff_base, LaurentPolynomial.smul_eq_C_mul]
    rfl

theorem overlapCoordinate_difference (p q : k[X]) :
    overlapCoordinate k (sectionDifference k z
      (polynomial k Side.zero p, polynomial k Side.infinity q)) = difference k z (p, q) := by
  rw [sectionDifference_polynomial, Charts.transition, map_sub, difference_apply]
  refine congrArg₂ (· - ·) ?_ (change_numerator k z q)
  change coeff k ((trivial (projection k Side.zero)).hom.val.app (op ⊤)
    (numerator (projection k Side.zero) p)) = _
  rw [trivial_numerator]
  exact first_polynomial k p

/-- The conjugacy holds for every section on each chart. -/
theorem compare_difference (s : Chart k Side.zero × Chart k Side.infinity) :
    overlapCoordinate k (sectionDifference k z s) =
      difference k z (coordinate k Side.zero s.1, coordinate k Side.infinity s.2) := by
  have h (i : Side.{u}) (t : Chart k i) : polynomial k i (coordinate k i t) = t :=
    (coordinate k i).injective (coordinate_polynomial k i _)
  have e := overlapCoordinate_difference k z (coordinate k Side.zero s.1)
    (coordinate k Side.infinity s.2)
  rw [h, h] at e
  exact e

theorem compare_range :
    (LinearMap.range (sectionDifference k z)).map (overlapCoordinate k).toLinearMap =
      LinearMap.range (difference k z) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, (compare_difference k z s).symm⟩
  · rintro _ ⟨⟨p, q⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, overlapCoordinate_difference k z p q⟩

/-- Degree-one quotient of the actual section difference on this cover. -/
abbrev SectionFirst := Intersection k ⧸ LinearMap.range (sectionDifference k z)

def sectionComparison : SectionFirst k z ≃ₗ[k] First k z :=
  Submodule.Quotient.equiv _ _ (overlapCoordinate k) (compare_range k z)

def sectionNormalForm : SectionFirst k z ≃ₗ[k] (Set.Ioo z (0 : ℤ) → k) :=
  (sectionComparison k z).trans (normalForm k z)

theorem sectionNormalForm_mk (s : Intersection k) (m : Set.Ioo z (0 : ℤ)) :
    sectionNormalForm k z (Submodule.Quotient.mk s) m = overlapCoordinate k s m.val := rfl

theorem section_finrank : Module.finrank k (SectionFirst k z) = (-z - 1).toNat :=
  (sectionComparison k z).finrank_eq.trans (first_finrank k z)

end
end GLC1.ProjectiveLine.Cech
