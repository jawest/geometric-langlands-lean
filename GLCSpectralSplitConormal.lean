import Mathlib.RingTheory.Smooth.Kaehler
import GLCSpectralLaurentTor

/-!
# The conormal comparison for a split augmentation

Reuse the pinned equivalence between square-zero sections and retractions of
the conormal-to-differentials map. No formal smoothness of the source is assumed.
-/

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace GLCSpectral.SplitConormal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

variable (R : Type u) (A : Type u) (B : Type u)
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

local notation "I" => RingHom.ker (algebraMap A B)

variable (s : B →ₐ[R] A)
variable (hs : (IsScalarTower.toAlgHom R A B).comp s = AlgHom.id R B)

include hs in
theorem surj : Function.Surjective (algebraMap A B) := by
  intro b
  refine ⟨s b, ?_⟩
  exact DFunLike.congr_fun hs b

include hs in
theorem injective : Function.Injective (kerCotangentToTensor R A B) := by
  let t : B →ₐ[R] (A ⧸ I ^ 2) := (IsScalarTower.toAlgHom R A _).comp s
  have h : (IsScalarTower.toAlgHom R A B).kerSquareLift.comp t = AlgHom.id R B := by
    ext b
    change (IsScalarTower.toAlgHom R A B).kerSquareLift (Ideal.Quotient.mk _ (s b)) = b
    exact DFunLike.congr_fun hs b
  let l := (retractionKerCotangentToTensorEquivSection (R := R) (P := A) (S := B) (surj R A B s hs)).symm ⟨t, h⟩
  have hl : Function.LeftInverse (fun y => l.val y) (kerCotangentToTensor R A B) := by
    intro x
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun l.prop x
  exact hl.injective

include hs in
theorem surjective (h : Function.Surjective (algebraMap R B)) :
    Function.Surjective (kerCotangentToTensor R A B) := by
  letI := KaehlerDifferential.subsingleton_of_surjective R B h
  apply LinearMap.range_eq_top.mp
  rw [KaehlerDifferential.range_kerCotangentToTensor R A B (surj R A B s hs)]
  apply top_unique
  intro x _
  change mapBaseChange R A B x = 0
  exact Subsingleton.elim _ _

/-- If the target is a quotient of the relative base and the augmentation is
split, the canonical conormal map is an isomorphism. -/
def comparison (h : Function.Surjective (algebraMap R B)) :
    Ideal.Cotangent I ≃ₗ[A] B ⊗[A] Ω[A⁄R] :=
  LinearEquiv.ofBijective (kerCotangentToTensor R A B)
    ⟨injective R A B s hs, surjective R A B s hs h⟩

@[simp]
theorem comparison_apply (h : Function.Surjective (algebraMap R B)) (x : I) :
    comparison R A B s hs h (Ideal.toCotangent I x) = 1 ⊗ₜ D R A x.1 := rfl

end
end GLCSpectral.SplitConormal

namespace GLCSpectral.LaurentUnit.Conormal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

open LaurentPolynomial
variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
set_option synthInstance.maxHeartbeats 120000

local instance : IsScalarTower k A k :=
  IsScalarTower.of_algebraMap_eq (fun x => (atOne_C k x).symm)
local notation "I" => RingHom.ker (algebraMap A k)

def cotangent : Ideal.Cotangent I ≃ₗ[A] k ⊗[A] Ω[A⁄k] :=
  GLCSpectral.SplitConormal.comparison k A k (Algebra.ofId k A)
    (by ext) (fun x => ⟨x, rfl⟩)

def equation : I := ⟨T 1 - 1, by
  change atOne k (T 1 - 1) = 0
  simp⟩

/-- The conormal generator maps to the logarithmic differential at the unit. -/
theorem generator_log :
    cotangent k (Ideal.toCotangent I (equation k)) =
      (1 : k) ⊗ₜ[A] ((T (-1) : A) • D k A (T 1)) := by
  change (1 : k) ⊗ₜ[A] D k A (T 1 - 1) =
    (1 : k) ⊗ₜ[A] ((T (-1) : A) • D k A (T 1))
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, TensorProduct.tmul_smul]
  rw [TensorProduct.smul_tmul']
  have h : (T (-1) : A) • (1 : k) = 1 := by
    change atOne k (T (-1)) * 1 = 1
    simp
  rw [h]

/-- Multiplication by the regular augmentation equation identifies its
principal ideal with the free rank-one Laurent module. -/
def principal : A ≃ₗ[A] I :=
  LinearEquiv.ofBijective ((boundary k).codRestrict I (fun a =>
    (exact_unit k (boundary k a)).mpr ⟨a, rfl⟩))
    ⟨fun _ _ h => regular k (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (exact_unit k (x : A)).mp x.prop
      exact ⟨a, Subtype.ext ha⟩⟩

theorem principal_one : principal k 1 = equation k := by
  apply Subtype.ext
  change (T 1 - 1 : A) * 1 = _
  exact mul_one _

/-- Passing the free generator through the quotient identifies the conormal
module with the residue module. -/
def linearCoordinate : Ideal.Cotangent I ≃ₗ[A] k := by
  let e : ((↥I) ⧸ (I • ⊤ : Submodule A I)) ≃ₗ[A] (A ⧸ I) :=
    Submodule.Quotient.equiv _ _ (principal k).symm (by
      change (I • (⊤ : Submodule A (↥I))).map (principal k).symm.toLinearMap = (I : Submodule A A)
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      exact (Ideal.smul_eq_mul _ _).trans (Ideal.mul_top _))
  exact e.trans ((Algebra.linearMap A k).quotKerEquivOfSurjective (resolution k).2.2.2)

theorem linearCoordinate_equation :
    linearCoordinate k (Ideal.toCotangent I (equation k)) = 1 := by
  rw [← principal_one k]
  change algebraMap A k ((principal k).symm (principal k 1)) = 1
  rw [LinearEquiv.symm_apply_apply, map_one]

open CategoryTheory

/-- Compare actual degree-one Mathlib Tor to the conormal module, matching
the two free-resolution and augmentation-ideal coordinates. -/
def fromTor :
    (((Tor (ModuleCat.{u} A) 1).obj (ModuleCat.of A k)).obj (ModuleCat.of A k) : Type u)
      ≃ₗ[A] Ideal.Cotangent I :=
  (Derived.torOne k).toLinearEquiv.trans (linearCoordinate k).symm

theorem fromTor_generator :
    fromTor k ((Derived.torOne k).inv (1 : k)) = Ideal.toCotangent I (equation k) := by
  apply (linearCoordinate k).injective
  rw [linearCoordinate_equation k]
  change (linearCoordinate k) ((linearCoordinate k).symm
    (((Derived.torOne k).hom ≫ 𝟙 _) ((Derived.torOne k).inv (1 : k)))) = 1
  rw [Category.comp_id, LinearEquiv.apply_symm_apply]
  change ((Derived.torOne k).inv ≫ (Derived.torOne k).hom) (1 : k) = 1
  rw [Iso.inv_hom_id]
  rfl

/-- The actual Tor generator lands in the logarithmic differential. -/
theorem tor_log :
    cotangent k (fromTor k ((Derived.torOne k).inv (1 : k))) =
      (1 : k) ⊗ₜ[A] ((T (-1) : A) • D k A (T 1)) := by
  rw [fromTor_generator, generator_log]

/-- The conormal comparison does not kill the generator after specialization. -/
theorem log_nonzero :
    (1 : k) ⊗ₜ[A] ((T (-1) : A) • D k A (T 1)) ≠ 0 := by
  rw [← generator_log]
  intro h
  have hz : Ideal.toCotangent I (equation k) = 0 :=
    (cotangent k).injective (h.trans (map_zero (cotangent k)).symm)
  have e := congrArg (linearCoordinate k) hz
  rw [linearCoordinate_equation, map_zero] at e
  exact one_ne_zero e

end
end GLCSpectral.LaurentUnit.Conormal
