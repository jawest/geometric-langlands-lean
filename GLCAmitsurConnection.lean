import GLCAmitsurRoundTrip
import Mathlib.RingTheory.Derivation.Basic

/-!
# Amitsur recovery for one derivation

The connection on a scalar extension differentiates both tensor factors.
Compatibility of the two derivations makes their sum balanced over A.
For a horizontal coaction the invariant equalizer is stable, and flat
recovery intertwines its extended connection with the given operator.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (canonical recover)

namespace GLCAmitsurConnection
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

variable {k : Type u} {A : Type v} {B : Type w}
  [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A connection along the specified derivation, with no extra directions. -/
structure Connection (d : Derivation k A A) (M : Type z)
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] where
  op : M →ₗ[k] M
  leibniz : ∀ (a : A) (m : M), op (a • m) = d a • m + a • op m

/-- The connection on the coefficient ring given by the derivation. -/
def regular (d : Derivation k A A) : Connection d A where
  op := d.toLinearMap
  leibniz a b := by
    change d (a * b) = d a * b + a * d b
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

variable [Algebra A B] [IsScalarTower k A B]
  {d : Derivation k A A} {e : Derivation k B B}
  (h : ∀ a : A, e (algebraMap A B a) = algebraMap A B (d a))

section Extend
variable {M : Type z} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  (C : Connection d M)

private def pair (e : Derivation k B B) : B →+ M →+ B ⊗[A] M where
  toFun b :=
    { toFun := fun m => e b ⊗ₜ[A] m + b ⊗ₜ[A] C.op m
      map_zero' := by simp
      map_add' := fun m n => by simp only [map_add, tmul_add, add_add_add_comm] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro m
    change e 0 ⊗ₜ[A] m + (0 : B) ⊗ₜ[A] C.op m = 0
    simp
  map_add' := by
    intro b c
    apply AddMonoidHom.ext
    intro m
    change e (b + c) ⊗ₜ[A] m + (b + c) ⊗ₜ[A] C.op m =
      (e b ⊗ₜ[A] m + b ⊗ₜ[A] C.op m) + (e c ⊗ₜ[A] m + c ⊗ₜ[A] C.op m)
    rw [map_add, add_tmul, add_tmul, add_add_add_comm]

omit [IsScalarTower k A B] in
include h in
private theorem balanced (a : A) (b : B) (m : M) :
    pair C e (a • b) m = pair C e b (a • m) := by
  have he : e (a • b) = a • e b + d a • b := by
    rw [Algebra.smul_def, e.leibniz, h, smul_eq_mul, smul_eq_mul, mul_comm b,
      Algebra.smul_def, Algebra.smul_def]
  change e (a • b) ⊗ₜ[A] m + (a • b) ⊗ₜ[A] C.op m =
    e b ⊗ₜ[A] (a • m) + b ⊗ₜ[A] C.op (a • m)
  rw [he, C.leibniz, add_tmul, tmul_add, tmul_smul, tmul_smul, tmul_smul, add_assoc]
  simp only [TensorProduct.smul_tmul']

private def tensorAdd : B ⊗[A] M →+ B ⊗[A] M :=
  TensorProduct.liftAddHom (pair C e) (balanced h C)

omit [IsScalarTower k A B] in
private theorem tensorAdd_tmul (b : B) (m : M) :
    tensorAdd h C (b ⊗ₜ[A] m) = e b ⊗ₜ[A] m + b ⊗ₜ[A] C.op m := rfl

/-- Scalar extension, including the derivative of the scalar coefficient. -/
def extend : Connection e (B ⊗[A] M) where
  op := {
    toFun := tensorAdd h C
    map_add' := map_add (tensorAdd h C)
    map_smul' := by
      intro r x
      change tensorAdd h C (r • x) = r • tensorAdd h C x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul b m =>
        rw [TensorProduct.smul_tmul', tensorAdd_tmul, tensorAdd_tmul, e.map_smul, smul_add,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
  leibniz := by
    intro b x
    change tensorAdd h C (b • x) = e b • x + b • tensorAdd h C x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, add_add_add_comm]
    | tmul c m =>
      rw [TensorProduct.smul_tmul', tensorAdd_tmul, tensorAdd_tmul, smul_eq_mul, e.leibniz,
        smul_eq_mul, smul_eq_mul, mul_comm c, add_tmul, smul_add,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp only [smul_eq_mul, add_assoc, add_left_comm]

theorem extend_tmul (b : B) (m : M) :
    (extend h C).op (b ⊗ₜ[A] m) = e b ⊗ₜ[A] m + b ⊗ₜ[A] C.op m := rfl

end Extend

section Descent
variable {P : Type z} [AddCommGroup P] [Module k P] [Module A P] [Module B P]
  [IsScalarTower k A P] [IsScalarTower k B P] [IsScalarTower A B P]
  (D : Datum A B P) (N : Connection e P)

/-- The same operator regarded as a connection over A. -/
def restrict : Connection d P where
  op := N.op
  leibniz a p := by
    rw [← IsScalarTower.algebraMap_smul B a p, N.leibniz, h,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]

/-- The actual coaction is horizontal for the tensor connection on B ⊗[A] P. -/
def Horizontal : Prop :=
  ∀ p : P, D.rho (N.op p) = (extend h (restrict h N)).op (D.rho p)

variable (H : Horizontal h D N)

include H in
theorem invariant_stable (p : invariants A B P D) :
    D.rho (N.op p.val) = 1 ⊗ₜ[A] N.op p.val := by
  have hp : D.rho p.val = 1 ⊗ₜ[A] p.val := p.property
  rw [H, hp, extend_tmul, e.map_one_eq_zero, zero_tmul, zero_add]
  rfl

/-- The connection on the actual equalizer submodule. -/
def descend : Connection d (invariants A B P D) where
  op := {
    toFun := fun p => ⟨N.op p.val, invariant_stable h D N H p⟩
    map_add' := fun p q => Subtype.ext (N.op.map_add p.val q.val)
    map_smul' := fun c p => Subtype.ext (N.op.map_smul c p.val) }
  leibniz a p := Subtype.ext ((restrict h N).leibniz a p.val)

theorem descend_val (p : invariants A B P D) :
    ((descend h D N H).op p).val = N.op p.val := rfl

/-- Flat recovery identifies the scalar-extended operator with the given
connection, on every tensor and without a finiteness hypothesis. -/
theorem recover_horizontal [Module.Flat A B] (x : B ⊗[A] invariants A B P D) :
    recover A B P D ((extend h (descend h D N H)).op x) = N.op (recover A B P D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [extend_tmul, map_add, GLCAmitsurEffective.recover_tmul,
      GLCAmitsurEffective.recover_tmul, GLCAmitsurEffective.recover_tmul, descend_val,
      N.leibniz]

/-- The recovery square determines the operator on the invariant module. -/
theorem descend_unique [Module.Flat A B] (C : Connection d (invariants A B P D))
    (hc : ∀ x : B ⊗[A] invariants A B P D,
      recover A B P D ((extend h C).op x) = N.op (recover A B P D x)) :
    C.op = (descend h D N H).op := by
  refine LinearMap.ext fun p => Subtype.ext ?_
  have hp := hc (1 ⊗ₜ[A] p)
  rw [extend_tmul, e.map_one_eq_zero, zero_tmul, zero_add,
    GLCAmitsurEffective.recover_tmul, GLCAmitsurEffective.recover_tmul, one_smul, one_smul] at hp
  exact hp

end Descent

/-- The canonical extension coaction satisfies the required horizontal square. -/
theorem canonical_horizontal {M : Type z} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (C : Connection d M) :
    Horizontal h (canonical A B M) (extend h C) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    rw [extend_tmul, map_add, GLCAmitsurEffective.canonical_tmul,
      GLCAmitsurEffective.canonical_tmul, GLCAmitsurEffective.canonical_tmul, extend_tmul]
    change _ = _ + b ⊗ₜ[A] (extend h C).op (1 ⊗ₜ[A] m)
    rw [extend_tmul, e.map_one_eq_zero, zero_tmul, zero_add]

/-- The other round trip intertwines operators via the actual base comparison. -/
theorem base_horizontal [Module.FaithfullyFlat A B]
    {M : Type z} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (C : Connection d M) (x : M) :
    (descend h (canonical A B M) (extend h C) (canonical_horizontal h C)).op
      (GLCAmitsurRoundTrip.baseEquiv A B M x) =
      GLCAmitsurRoundTrip.baseEquiv A B M (C.op x) := by
  apply Subtype.ext
  change (extend h C).op (1 ⊗ₜ[A] x) = 1 ⊗ₜ[A] C.op x
  rw [extend_tmul, e.map_one_eq_zero, zero_tmul, zero_add]

end
end GLCAmitsurConnection
