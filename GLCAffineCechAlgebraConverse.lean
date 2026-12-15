import GLCAffineCechAlgebra
import GLCAmitsurOverlapConverse

/-!
# Multiplicative coactions from affine overlap algebra isomorphisms

The input is an isomorphism between the two scalar extensions of C over
the overlap ring. The diagonal and Čech cocycle are tested in tensor
coordinates. The exchange of scalar actions follows from overlap linearity.
-/

open TensorProduct GLCAffineOverlapModule GLCAffineCechAlgebra
open GLCAmitsurOverlap (rightScalar rightScalar_tmul rightScalar_one)
open GLCAmitsurOverlapRing (action action_tmul)
open GLCAmitsurOverlapConverse
open Algebra.TensorProduct (includeLeft includeRight)

namespace GLCAffineCechAlgebraConverse
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 500

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] C)
local notation "V" => (R ⊗[B] C)
local notation "E" => (B ⊗[A] C)
attribute [local instance] GLCAffineCechAlgebra.overlapAlgebra
local instance targetTower : IsScalarTower A L V := inferInstanceAs (IsScalarTower A R V)

/-- In the first extension the unused B-coordinate is the second one. -/
def leftInsert : E →ₐ[A] U :=
  Algebra.TensorProduct.lift
    ((includeLeft : L →ₐ[A] U).comp (includeRight : B →ₐ[A] L))
    ((includeRight : C →ₐ[B] U).restrictScalars A) (fun _ _ => Commute.all _ _)

theorem leftInsert_tmul (b : B) (c : C) :
    leftInsert A B C (b ⊗ₜ[A] c) = ((1 : B) ⊗ₜ[A] b) ⊗ₜ[B] c := by
  change (((1 : B) ⊗ₜ[A] b) ⊗ₜ[B] (1 : C)) * ((1 : L) ⊗ₜ[B] c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The existing second-tower coordinates preserve the algebra structure. -/
def rightCoordinates : V ≃ₐ[A] E :=
  (AlgEquiv.ofBijective (rightInsert A B C) (by
    rw [show ⇑(rightInsert A B C) = ⇑(rightEquiv A B C).symm from
      funext (rightInsert_apply A B C)]
    exact (rightEquiv A B C).symm.bijective)).symm

theorem rightCoordinates_apply (v : V) :
    rightCoordinates A B C v = rightEquiv A B C v := by
  apply (rightCoordinates A B C).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change v = rightInsert A B C (rightEquiv A B C v)
  rw [rightInsert_apply, LinearEquiv.symm_apply_apply]

variable (φ : ((B ⊗[A] B) ⊗[B] C) ≃ₐ[B ⊗[A] B] (RightRing A B ⊗[B] C))

/-- Conjugate the supplied map into the tensor coordinates of the linear converse. -/
def coordinates : E →ₐ[A] E :=
  (rightCoordinates A B C).toAlgHom.comp
    ((φ.toAlgHom.restrictScalars A).comp (leftInsert A B C))

local notation "F" => coordinates A B C φ

theorem coordinates_tmul (b : B) (c : C) :
    F (b ⊗ₜ[A] c) = rightEquiv A B C (φ (((1 : B) ⊗ₜ[A] b) ⊗ₜ[B] c)) := by
  change rightCoordinates A B C (φ (leftInsert A B C (b ⊗ₜ[A] c))) = _
  rw [leftInsert_tmul, rightCoordinates_apply]

private theorem scalar (b d : B) (x : U) :
    rightEquiv A B C (φ ((b ⊗ₜ[A] d) • x)) =
      b • rightScalar A B C d (rightEquiv A B C (φ x)) := by
  rw [map_smul]
  let z : R := b ⊗ₜ[A] d
  refine (congrArg (fun y : RightModule A B C => (show E from y))
    ((rightEquiv A B C).map_smul z (φ x))).trans ?_
  exact action_tmul A B C b d (rightEquiv A B C (φ x))

theorem coordinates_left (b : B) (x : E) :
    F (b • x) = rightScalar A B C b (F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul d c =>
    change F ((b * d) ⊗ₜ[A] c) = _
    rw [coordinates_tmul, coordinates_tmul]
    have h := scalar A B C φ 1 b (((1 : B) ⊗ₜ[A] d) ⊗ₜ[B] c)
    rw [smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_smul] at h
    exact h

theorem coordinates_right (b : B) (x : E) :
    F (rightScalar A B C b x) = b • F x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul d c =>
    rw [rightScalar_tmul, coordinates_tmul, coordinates_tmul]
    have h := scalar A B C φ b 1 (((1 : B) ⊗ₜ[A] d) ⊗ₜ[B] c)
    rw [smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      rightScalar_one] at h
    rw [← TensorProduct.smul_tmul]
    change rightEquiv A B C (φ (((b * 1) ⊗ₜ[A] d) ⊗ₜ[B] c)) = _
    rw [mul_one]
    exact h

local notation "μ" => GLCAmitsurCoaction.counit A B C
local notation "S" => GLCAmitsurTriple.swap A B C

/-- Diagonal and Čech identities in the affine tensor presentation.
T extends the supplied transition on the last two factors. S swaps the
two outer B-factors. The braid is tested on every triple tensor. -/
structure Laws : Prop where
  diagonal : ∀ x : E, μ (F x) = μ x
  cocycle : ∀ x : B ⊗[A] E,
    (F).toLinearMap.lTensor B (S ((F).toLinearMap.lTensor B x)) =
      S ((F).toLinearMap.lTensor B (S x))

variable (h : Laws A B C φ)

/-- Only the diagonal and triple condition are imposed on the algebra
isomorphism. Its two scalar identities were proved above. -/
def overlap : Overlap A B C where
  map := (F).toLinearMap
  left := coordinates_left A B C φ
  right := coordinates_right A B C φ
  diagonal := h.diagonal
  braid := h.cocycle

local notation "O" => overlap A B C φ h

/-- Recover the multiplicative coaction by evaluating on the unit tensor. -/
def toDatum : GLCAmitsurAlgebra.Datum A B C where
  rho := AlgHom.ofLinearMap (rho A B C O)
    (by
      change F ((1 : B) ⊗ₜ[A] (1 : C)) = 1
      exact map_one F)
    (by
      intro c d
      change F ((1 : B) ⊗ₜ[A] (c * d)) = F ((1 : B) ⊗ₜ[A] c) * F ((1 : B) ⊗ₜ[A] d)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  counit_rho := (toCoaction A B C O).counit_rho
  coassoc := (toCoaction A B C O).coassoc

theorem toDatum_rho (c : C) :
    (toDatum A B C φ h).rho c = rightEquiv A B C (φ ((1 : L) ⊗ₜ[B] c)) :=
  coordinates_tmul A B C φ 1 c

/-- Reconstruction returns the supplied isomorphism on the actual extensions. -/
theorem transition_toDatum : transition A B C (toDatum A B C φ h) = φ := by
  have unit (c : C) :
      rightInsert A B C ((toDatum A B C φ h).rho c) = φ ((1 : L) ⊗ₜ[B] c) := by
    rw [toDatum_rho, rightInsert_apply, LinearEquiv.symm_apply_apply]
  apply AlgEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul z c =>
    rw [transition_tmul, unit, ← φ.commutes, ← map_mul]
    change φ ((z ⊗ₜ[B] (1 : C)) * ((1 : L) ⊗ₜ[B] c)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (D : GLCAmitsurAlgebra.Datum A B C)
local notation "d₀" => GLCAmitsurAlgebra.linearDatum A B C D
local notation "τ" => transition A B C D

/-- The forward transition has exactly the tensor coordinates used by
the existing linear diagonal and triple proofs. -/
theorem coordinates_transition :
    (coordinates A B C τ).toLinearMap = GLCAmitsurOverlap.transition A B C d₀ := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    have hb : (b ⊗ₜ[A] c : E) = b • ((1 : B) ⊗ₜ[A] c) := by
      change b ⊗ₜ[A] c = (b * 1) ⊗ₜ[A] c
      rw [mul_one]
    change coordinates A B C τ (b ⊗ₜ[A] c) = _
    rw [GLCAmitsurOverlap.transition_tmul, hb, coordinates_left, coordinates_tmul]
    exact congrArg (rightScalar A B C b)
      (GLCAffineCechTransition.cechTransition_unit A B C d₀ c)

theorem transition_laws : Laws A B C τ where
  diagonal x := by
    change μ ((coordinates A B C τ).toLinearMap x) = _
    rw [coordinates_transition]
    exact GLCAmitsurTriple.counit_transition A B C d₀ x
  cocycle x := by
    rw [coordinates_transition]
    exact GLCAmitsurTriple.braid_apply A B C d₀ x

theorem toDatum_transition :
    toDatum A B C τ (transition_laws A B C D) = D := by
  have ext (X Y : GLCAmitsurAlgebra.Datum A B C) (he : X.rho = Y.rho) : X = Y := by
    cases X
    cases Y
    cases he
    rfl
  apply ext
  apply AlgHom.ext
  intro c
  rw [toDatum_rho]
  exact GLCAffineCechTransition.cechTransition_unit A B C d₀ c

/-- On a fixed algebra the two constructions are inverse. -/
def datumEquiv : GLCAmitsurAlgebra.Datum A B C ≃ {e : U ≃ₐ[L] V // Laws A B C e} where
  toFun X := ⟨transition A B C X, transition_laws A B C X⟩
  invFun e := toDatum A B C e.val e.property
  left_inv := toDatum_transition A B C
  right_inv e := Subtype.ext (transition_toDatum A B C e.val e.property)

end
end GLCAffineCechAlgebraConverse
