import GLCAmitsurOverlap

/-!
# Diagonal and triple-overlap identities for the affine transition

On the triple tensor, S swaps the first two scalar positions and T
is the coaction transition on the last two positions. Their braid
checks compatibility of the overlap transitions on all triple tensors.
-/

open TensorProduct
open GLCAmitsurOverlap
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurTriple

universe u v w

variable (A : Type u) (B : Type v) (P : Type w)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "E[" X "]" => (B ⊗[A] X)
local notation "μ" => GLCAmitsurCoaction.counit A B P

variable (D : GLCAmitsurCoaction.Datum A B P)

theorem counit_rightScalar (b : B) (x : E[P]) :
    μ (rightScalar A B P b x) = b • μ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => simp [smul_comm c b p]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Pulling the transition back along the multiplication diagonal acts trivially. -/
theorem counit_transition (x : E[P]) : μ (transition A B P D x) = μ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => rw [transition_tmul, counit_rightScalar, D.counit_rho,
      GLCAmitsurCoaction.counit_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module B P] [IsScalarTower A B P] in
/-- Exchange the two outer ring factors. -/
noncomputable def swap : E[E[P]] →ₗ[A] E[E[P]] :=
  (TensorProduct.leftComm A B B P).toLinearMap

/-- Extend the overlap map over the outer ring factor. -/
noncomputable def inner : E[E[P]] →ₗ[A] E[E[P]] :=
  (transition A B P D).lTensor B

local notation "S" => swap A B P
local notation "T" => inner A B P D

omit [Module B P] [IsScalarTower A B P] in
@[simp] theorem swap_tmul (b c : B) (p : P) :
    S (b ⊗ₜ[A] (c ⊗ₜ[A] p)) = c ⊗ₜ[A] (b ⊗ₜ[A] p) := by
  simp [swap]

@[simp] theorem inner_tmul (b : B) (x : E[P]) :
    T (b ⊗ₜ[A] x) = b ⊗ₜ[A] transition A B P D x := rfl

omit [Module B P] [IsScalarTower A B P] in
theorem swap_unit (x : E[P]) :
    S (1 ⊗ₜ[A] x) =
      AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => rw [swap_tmul, AlgebraTensorModule.lTensor_tmul]; rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

theorem inner_swap_unit (x : E[P]) :
    T (S (1 ⊗ₜ[A] x)) =
      AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => rw [swap_tmul, inner_tmul, transition_unit,
      AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The normalized triple identity reduces to coassociativity. -/
theorem braid_unit (p : P) :
    T (S (T (1 ⊗ₜ[A] (1 ⊗ₜ[A] p)))) = S (T (S (1 ⊗ₜ[A] (1 ⊗ₜ[A] p)))) := by
  simp only [swap_tmul, inner_tmul, transition_unit]
  rw [inner_swap_unit, D.coassoc, swap_unit]

omit [Module B P] [IsScalarTower A B P] in
/-- Multiplication through the middle scalar factor. -/
noncomputable def middle (b : B) : E[E[P]] →ₗ[A] E[E[P]] :=
  (b • (LinearMap.id : E[P] →ₗ[A] E[P])).lTensor B

/-- Multiplication through the last, module factor. -/
noncomputable def last (b : B) : E[E[P]] →ₗ[A] E[E[P]] :=
  (rightScalar A B P b).lTensor B

local notation "M" => middle A B P
local notation "R" => last A B P

omit [Module B P] [IsScalarTower A B P] in
@[simp] theorem middle_tmul (b c : B) (x : E[P]) :
    M b (c ⊗ₜ[A] x) = c ⊗ₜ[A] (b • x) := rfl

@[simp] theorem last_tmul (b c : B) (x : E[P]) :
    R b (c ⊗ₜ[A] x) = c ⊗ₜ[A] (rightScalar A B P b x) := rfl

omit [Module B P] [IsScalarTower A B P] in
theorem swap_first (b : B) (x : E[E[P]]) : S (b • x) = M b (S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d p =>
      change S ((b * c) ⊗ₜ[A] (d ⊗ₜ[A] p)) = _
      rw [swap_tmul, swap_tmul, middle_tmul]; rfl
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, smul_add, map_add, hy, hz]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

omit [Module B P] [IsScalarTower A B P] in
theorem swap_middle (b : B) (x : E[E[P]]) : S (M b x) = b • S x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d p =>
      rw [middle_tmul]
      change S (c ⊗ₜ[A] ((b * d) ⊗ₜ[A] p)) = _
      rw [swap_tmul, swap_tmul]; rfl
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, smul_add, map_add, hy, hz]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem swap_last (b : B) (x : E[E[P]]) : S (R b x) = R b (S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d p => simp
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem inner_first (b : B) (x : E[E[P]]) : T (b • x) = b • T x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y => rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem inner_middle (b : B) (x : E[E[P]]) : T (M b x) = R b (T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y => simp [transition_left]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem inner_last (b : B) (x : E[E[P]]) : T (R b x) = M b (T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y => simp [transition_right]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The two triple-overlap composites agree on all tensors, not just the unit generators. -/
theorem braid_apply (x : E[E[P]]) : T (S (T x)) = S (T (S x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c p =>
      let z : E[E[P]] := 1 ⊗ₜ[A] (1 ⊗ₜ[A] p)
      have hz : b ⊗ₜ[A] (c ⊗ₜ[A] p) = b • M c z := by
        change _ = b • M c (1 ⊗ₜ[A] (1 ⊗ₜ[A] p))
        rw [middle_tmul]
        change _ = (b * 1) ⊗ₜ[A] ((c * 1) ⊗ₜ[A] p)
        simp
      rw [hz]
      simp only [inner_first, swap_first, inner_middle, swap_middle, inner_last, swap_last]
      exact congrArg (fun x => R b (M c x)) (braid_unit A B P D p)
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The braid as an actual equality of linear maps on the triple overlap. -/
theorem braid : LinearMap.comp T (LinearMap.comp S T) = LinearMap.comp S (LinearMap.comp T S) :=
  LinearMap.ext (braid_apply A B P D)

end GLCAmitsurTriple
