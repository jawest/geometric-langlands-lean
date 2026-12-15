import GLCAffineCechTransition
import GLCAmitsurAlgebra

/-!
# The affine Čech transition as an overlap algebra equivalence

The coaction is supplied as a B-algebra map satisfying the counit and
coassociativity laws. No flatness is needed. The two scalar extensions
use the left and right B-algebra structures on the overlap ring.
-/

open TensorProduct GLCAffineOverlapModule GLCAffineCechTransition GLCAmitsurAlgebra
open Algebra.TensorProduct (includeLeft includeRight)

namespace GLCAffineCechAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 300

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable (D : Datum A B C)

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] C)
local notation "V" => (R ⊗[B] C)
local notation "E" => (B ⊗[A] C)
local notation "T" => cechTransition A B C (linearDatum A B C D)

/-- Put the cover coefficient into the first overlap slot. The action used
to form the target tensor product is through the second slot. -/
def rightInsert : E →ₐ[A] V :=
  Algebra.TensorProduct.lift
    ((includeLeft : R →ₐ[A] V).comp (includeLeft : B →ₐ[A] L))
    ((includeRight : C →ₐ[B] V).restrictScalars A) (fun _ _ => Commute.all _ _)

@[simp] theorem rightInsert_tmul (b : B) (c : C) :
    rightInsert A B C (b ⊗ₜ[A] c) =
      (show R from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] c := by
  change ((show R from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] (1 : C)) *
    ((1 : R) ⊗ₜ[B] c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem rightInsert_apply (x : E) :
    rightInsert A B C x = (rightEquiv A B C).symm x := by
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero (rightEquiv A B C).symm).symm
  | tmul b c => rw [rightInsert_tmul, rightEquiv_symm_tmul]
  | add x y hx hy =>
    rw [map_add, hx, hy]
    exact (map_add (rightEquiv A B C).symm x y).symm

-- Both tensor products are algebras over the same underlying overlap ring.
local instance overlapAlgebra : Algebra L V := inferInstanceAs (Algebra R V)

/-- The existing linear transition, with the actual tensor carriers exposed. -/
def linear : U ≃ₗ[L] V := T

theorem linear_tmul (z : L) (c : C) :
    linear A B C D (z ⊗ₜ[B] c) = algebraMap L V z * rightInsert A B C (D.rho c) := by
  have h : linear A B C D ((1 : L) ⊗ₜ[B] c) = rightInsert A B C (D.rho c) := by
    rw [rightInsert_apply]
    apply (rightEquiv A B C).injective
    rw [LinearEquiv.apply_symm_apply]
    exact cechTransition_unit A B C (linearDatum A B C D) c
  have hz : z • ((1 : L) ⊗ₜ[B] c) = z ⊗ₜ[B] c := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← hz, map_smul, h, Algebra.smul_def]

/-- The two scalar extensions are isomorphic as overlap algebras. -/
def transition : U ≃ₐ[L] V :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (linear A B C D)
    (by
      intro z w c d
      rw [linear_tmul, linear_tmul, linear_tmul, map_mul, map_mul, map_mul,
        mul_mul_mul_comm])
    (by rw [linear_tmul, map_one, map_one, map_one, one_mul])

theorem transition_apply (x : U) : transition A B C D x = T x := rfl

@[simp] theorem transition_tmul (z : L) (c : C) :
    transition A B C D (z ⊗ₜ[B] c) = algebraMap L V z * rightInsert A B C (D.rho c) :=
  linear_tmul A B C D z c

theorem linear_one : linear A B C D 1 = 1 := map_one (transition A B C D)

theorem linear_mul (x y : U) :
    linear A B C D (x * y) = linear A B C D x * linear A B C D y :=
  map_mul (transition A B C D) x y

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GLCAffineOverlapScheme

local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "e" => transition A B C D

/-- Contravariance of Spec takes the algebra comparison from left to right
to an isomorphism from the second geometric pullback to the first. -/
def specTransition : pullback (second A B) p ≅ pullback (first A B) p :=
  pullbackSpecIso B R C ≪≫ Scheme.Spec.mapIso (e).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso B L C).symm

private theorem over_overlap :
    Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* U)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* V)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun z => (e).commutes z)

/-- The isomorphism lies over the identity of the double overlap. -/
theorem specTransition_fst :
    (specTransition A B C D).hom ≫ pullback.fst (first A B) p =
      pullback.fst (second A B) p := by
  change ((pullbackSpecIso B R C).hom ≫
    Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫ (pullbackSpecIso B L C).inv) ≫
    pullback.fst _ _ = pullback.fst _ _
  rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, over_overlap,
    pullbackSpecIso_hom_fst]

private theorem over_coordinate :
    Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (includeRight : C →ₐ[B] U).toRingHom) =
    Spec.map (CommRingCat.ofHom ((rightInsert A B C).toRingHom.comp D.rho.toRingHom)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (e) ((1 : L) ⊗ₜ[B] c) = rightInsert A B C (D.rho c)
  rw [transition_tmul, map_one, one_mul]

/-- On the coordinate projection the induced scheme morphism is the spectrum
of the supplied coaction followed, on rings, by the first-slot insertion. -/
theorem specTransition_snd :
    (specTransition A B C D).hom ≫ pullback.snd (first A B) p =
      (pullbackSpecIso B R C).hom ≫
        Spec.map (CommRingCat.ofHom ((rightInsert A B C).toRingHom.comp D.rho.toRingHom)) := by
  change ((pullbackSpecIso B R C).hom ≫
    Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫ (pullbackSpecIso B L C).inv) ≫
    pullback.snd _ _ = _
  rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd]
  exact congrArg (fun f => (pullbackSpecIso B R C).hom ≫ f) (over_coordinate A B C D)

end
end GLCAffineCechAlgebra
