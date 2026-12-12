import GLCDgMappingInvariance
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Shifts of the linear mapping complex

Shifting the target shifts the Hom complex by the same integer. Shifting
the source shifts it by the opposite integer. The comparisons below are
linear isomorphisms of cochain complexes, with Mathlib's signs.
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex
set_option warningAsError true

universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [Ring R] [Linear R A]
variable (F G : CochainComplex A ℤ)

/-- Target shift, with the right-shift equivalence on cochains in each degree. -/
def linearHomTargetShiftIso (a : ℤ) :
    (linearHomComplex R F G)⟦a⟧ ≅ linearHomComplex R F (G⟦a⟧) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Cochain.rightShiftLinearEquiv R F G (i+a) a i rfl).toModuleIso)
    (fun i j _ => by
      ext z
      change δ i j (z.rightShift a i rfl) =
        (a.negOnePow • δ (i+a) (j+a) z).rightShift a j rfl
      rw [Cochain.δ_rightShift, Cochain.rightShift_units_smul])

/-- Source shift, with the signed left-shift equivalence on cochains in each degree. -/
def linearHomSourceShiftIso (a : ℤ) :
    (linearHomComplex R F G)⟦-a⟧ ≅ linearHomComplex R (F⟦a⟧) G :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Cochain.leftShiftLinearEquiv R F G (i + -a) a i (by simp [add_assoc])).toModuleIso)
    (fun i j _ => by
      ext z
      change δ i j (z.leftShift a i (by simp [add_assoc])) =
        ((-a).negOnePow • δ (i + -a) (j + -a) z).leftShift a j (by simp [add_assoc])
      rw [Cochain.δ_leftShift, Cochain.leftShift_units_smul, Int.negOnePow_neg])

/-- The degreewise forward map of the target comparison. -/
@[simp] theorem linearHomTargetShiftIso_hom_apply (a i : ℤ) (z : Cochain F G (i+a)) :
    ((linearHomTargetShiftIso R F G a).hom.f i).hom z = z.rightShift a i rfl := rfl

/-- The degreewise forward map of the source comparison. -/
@[simp] theorem linearHomSourceShiftIso_hom_apply (a i : ℤ) (z : Cochain F G (i + -a)) :
    ((linearHomSourceShiftIso R F G a).hom.f i).hom z = z.leftShift a i (by simp [add_assoc]) := rfl

/-- The source comparison is natural in the unshifted target. -/
theorem linearHomSourceShiftIso_naturality_target {H : CochainComplex A ℤ} (g : G ⟶ H) (a : ℤ) :
    (CategoryTheory.shiftFunctor _ (-a)).map (postcompose (R := R) (F := F) g) ≫
      (linearHomSourceShiftIso R F H a).hom =
    (linearHomSourceShiftIso R F G a).hom ≫ postcompose (R := R) g := by
  ext1 i
  ext z
  change (z.comp (Cochain.ofHom g) (add_zero (i + -a))).leftShift a i (by simp [add_assoc]) =
    (z.leftShift a i (by simp [add_assoc])).comp (Cochain.ofHom g) (add_zero i)
  exact Cochain.leftShift_comp_zero_cochain z a i (by simp [add_assoc]) _

/-- The signed source comparison as a natural isomorphism of mapping functors. -/
def mappingInTarget_sourceShiftIso (a : ℤ) :
    mappingInTarget R F ⋙ CategoryTheory.shiftFunctor _ (-a) ≅ mappingInTarget R (F⟦a⟧) :=
  NatIso.ofComponents (fun G => linearHomSourceShiftIso R F G a)
    (fun g => linearHomSourceShiftIso_naturality_target R F _ g a)

/-- The target comparison is natural in the unshifted source. -/
theorem linearHomTargetShiftIso_naturality_source {E : CochainComplex A ℤ} (f : E ⟶ F) (a : ℤ) :
    (CategoryTheory.shiftFunctor _ a).map (precompose (R := R) (G := G) f) ≫
      (linearHomTargetShiftIso R E G a).hom =
    (linearHomTargetShiftIso R F G a).hom ≫ precompose (R := R) f := by
  ext1 i
  ext z
  change ((Cochain.ofHom f).comp z (zero_add (i+a))).rightShift a i rfl =
    (Cochain.ofHom f).comp (z.rightShift a i rfl) (zero_add i)
  ext p q hpq
  have hpq' : p + (i+a) = q+a := by
    simpa only [add_assoc] using congrArg (fun x : ℤ => x+a) hpq
  rw [Cochain.rightShift_v _ a i rfl p q hpq (q+a) hpq',
    Cochain.comp_v _ _ _ p p (q+a) (add_zero p) hpq',
    Cochain.comp_v _ _ _ p p q (add_zero p) hpq,
    Cochain.rightShift_v z a i rfl p q hpq (q+a) hpq', Category.assoc]

/-- An odd source shift sends the identity cochain to minus the identity
on the component from degree −1 to degree 0. -/
theorem linearHomSourceShiftIso_one_id_component :
    (((linearHomSourceShiftIso R F F 1).hom.f 1).hom (Cochain.ofHom (𝟙 F))).v
      (-1) 0 (by decide) = -(𝟙 (F.X 0)) := by
  rw [linearHomSourceShiftIso_hom_apply,
    Cochain.leftShift_v _ 1 1 (by decide) (-1) 0 (by decide) 0 (by decide)]
  simp [CochainComplex.shiftFunctorObjXIso]

end GLCFoundations
