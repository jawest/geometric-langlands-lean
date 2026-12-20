import GLCSpectralLaurentUnit
import GLCProjectiveRigidScale

/-! A chosen linear comparison of two normalized test lines. The inversion
sign below is for Kähler forms on the overlap with fixed Čech order. -/

open CategoryTheory DualNumber TrivSqZeroExt
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart
open scoped TensorProduct
namespace GLCSpectral.LaurentUnit.Sign
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 130000
variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] GLCSpectral.LaurentUnit.residue
attribute [local instance high] Semiring.toModule

/-- Degree −1 inside the tensor of the free resolution with the residue field. -/
def line : Submodule k (k ⊗[A] DualNumber A) :=
  (part k (-1)).comap (exterior k A).toLinearEquiv.toLinearMap

def coefficient : part k (-1) ≃ₗ[k] k where
  toFun x := x.val.snd
  invFun a := ⟨inr a, fun _ => rfl, fun h => (h rfl).elim⟩
  left_inv x := Subtype.ext (TrivSqZeroExt.ext (x.property.1 (by decide)).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Send the odd coefficient to the shifted residue class of that coefficient. -/
def identify : line k ≃ₗ[k] (Rigid.coefficients k (-1)).homology 0 :=
  ((exterior k A).toLinearEquiv.ofSubmodule' (part k (-1))).trans
    ((coefficient k).trans (Rigid.shifted k).symm.toLinearEquiv)

theorem read (x : line k) :
    (Rigid.shifted k).hom (identify k x) = (exterior k A x.val).snd := by
  change (Rigid.shifted k).hom ((Rigid.shifted k).inv ((exterior k A x.val).snd)) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem formula (x : line k) :
    identify k x = (exterior k A x.val).snd • Rigid.shiftedClass k (DeRham.dlog k) := by
  apply (Rigid.shifted k).toLinearEquiv.injective
  change (Rigid.shifted k).hom _ = (Rigid.shifted k).hom _
  rw [read, map_smul, Rigid.witness, smul_eq_mul, mul_one]

theorem tensor (a : k) (b : A) :
    identify k ⟨a ⊗ₜ[A] inr b, (graded k a b).2⟩ =
      (a * atOne k b) • Rigid.shiftedClass k (DeRham.dlog k) := by
  rw [formula]
  simp only [(pure k a (inr b)).2, snd_inr]

def basis : line k := ⟨odd k, (generator k).2.1⟩

theorem normalized : identify k (basis k) = Rigid.shiftedClass k (DeRham.dlog k) := by
  rw [formula, show (basis k).val = odd k from rfl, (generator k).1]
  change (1 : k) • _ = _
  rw [one_smul]

/-- Restrict the action induced by the semilinear lift to the odd line. -/
def transport (F : Lift k) (x : line k) : line k :=
  ⟨(exterior k A).symm (carried k F (exterior k A x.val)), by
    change exterior k A _ ∈ part k (-1)
    rw [AlgEquiv.apply_symm_apply]
    exact ⟨fun h => x.property.1 h,fun h => (h rfl).elim⟩⟩

theorem transport_tensor (F : Lift k) (a : k) (b : A) :
    (transport k F ⟨a ⊗ₜ[A] inr b, (graded k a b).2⟩).val =
      a ⊗ₜ[A] liftOdd F.sub F.factor (inr b) := by
  apply (exterior k A).injective
  simp only [transport, AlgEquiv.apply_symm_apply, induced]

theorem effect (F : Lift k) (x : line k) :
    identify k (transport k F x) = atOne k F.factor • identify k x := by
  rw [formula, formula k x]
  simp only [transport, AlgEquiv.apply_symm_apply, carried, liftOdd_snd, RingHom.id_apply,
    mul_smul]

theorem doubling (x : line k) :
    identify k (transport k (square k) x) = Rigid.action k (identify k x) := by
  rw [effect, formula, map_smul, Rigid.scale, smul_comm]
  simp [square, one_add_one_eq_two]

open Cech Forms KaehlerDifferential
open LaurentPolynomial (T invert)

/-- Pull the overlap form back by X ↦ X⁻¹. Keep the order of the two charts fixed. -/
def reciprocal (s : Intersection k) : Intersection k :=
  (overlapCoordinate k).symm (laurentFrame k
    (pullForm k invert.toAlgHom (overlapCoordinate k s • D k A (T 1))))

theorem reciprocal_coeff (f : A) :
    laurentFrame k (pullForm k invert.toAlgHom (f • D k A (T 1))) (-1) = -f (-1) := by
  have e : laurentFrame k (pullForm k invert.toAlgHom (f • D k A (T 1))) =
      -(invert f * T (-2)) := by
    rw [pullForm_smul, invert_dX, map_smul, map_smul, laurentFrame_dX,
      smul_eq_mul, smul_eq_mul, mul_one, mul_neg]
    rfl
  rw [e]
  exact congrArg Neg.neg ((AddMonoidAlgebra.mul_single_apply (invert f) 1 (-2) (-1)).trans
    (mul_one _))

theorem reciprocal_class (s : Intersection k) :
    Rigid.shiftedClass k (reciprocal k s) = -Rigid.shiftedClass k s := by
  have e (t : Intersection k) :
      (Rigid.shifted k).hom (Rigid.shiftedClass k t) = DeRham.residue k t :=
    ConcreteCategory.congr_hom (Rigid.read_shifted k) t
  have h : DeRham.residue k (reciprocal k s) = -DeRham.residue k s := by
    change overlapCoordinate k (reciprocal k s) (-1) = -overlapCoordinate k s (-1)
    rewrite [reciprocal, LinearEquiv.apply_symm_apply]
    exact reciprocal_coeff k _
  apply (Rigid.shifted k).toLinearEquiv.injective
  exact (e _).trans (h.trans ((congrArg Neg.neg (e s).symm).trans
    (map_neg (Rigid.shifted k).hom.hom (Rigid.shiftedClass k s)).symm))

theorem inversion (x : line k) :
    identify k (transport k (inverse k) x) =
      Rigid.shiftedClass k (reciprocal k ((exterior k A x.val).snd • DeRham.dlog k)) := by
  rw [effect, reciprocal_class, map_smul, formula]
  change atOne k (-T (-1)) • _ = _
  rw [map_neg, atOne_T, neg_one_smul]

end
end GLCSpectral.LaurentUnit.Sign
