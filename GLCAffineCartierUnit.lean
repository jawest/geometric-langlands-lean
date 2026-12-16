import GLCAffineCartier

/-!
# Horizontal tensors

Projection on the regular module lands in the image of k[Y].
Its tensor product with the identity splits insertion of 1 and
identifies the horizontal submodule of scalar extension.
-/

open CategoryTheory Polynomial TensorProduct GLCAmitsurConnection GLCAffineTaylor
namespace GLCAffineCartier
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "S₀" => scalars k p
local notation "d₀" => regular (derivative' (R := k))

/-- Return the Taylor projection of a polynomial as an element of k[X^p]. -/
def baseProjection : k[X] →ₗ[S₀] S₀ where
  toFun f := ⟨projector p d₀ f, by
    have h : derivative (projector p d₀ f) = 0 :=
      horizontal p d₀ (regular_nilpotent p) f
    exact (expand k p).mem_range.mpr ⟨_, expand_contract p h (NeZero.ne p)⟩⟩
  map_add' a b := Subtype.ext (map_add (projector p d₀) a b)
  map_smul' a b := Subtype.ext (map_smul (projector p d₀) a b)

theorem baseProjection_one : baseProjection k p 1 = 1 :=
  Subtype.ext (fixes p d₀ 1 derivative_one)

variable {k p} (M : ModuleCat.{u} (scalars k p))

def collapse : (k[X] ⊗[S₀] M) →ₗ[S₀] M :=
  (TensorProduct.lid S₀ M).toLinearMap.comp
    (TensorProduct.map (baseProjection k p) LinearMap.id)

theorem collapse_tmul (a : k[X]) (m : M) :
    collapse M (a ⊗ₜ[S₀] m) = baseProjection k p a • m := by
  simp only [collapse, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

omit [NeZero p] in
theorem projector_tmul (a : k[X]) (m : M) :
    projector p (canonical M) (a ⊗ₜ[S₀] m) = projector p d₀ a ⊗ₜ[S₀] m := by
  rw [projector_apply, projector_apply, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [iterate_tmul, TensorProduct.smul_tmul']

/-- The unit on the base module. -/
def insertOne : M →ₗ[S₀] invariant (extendObj M) :=
  (TensorProduct.mk S₀ k[X] M 1).codRestrict _ (fun m => by
    change (canonical M).op (1 ⊗ₜ[S₀] m) = 0
    rw [canonical_tmul, derivative_one, zero_tmul])

theorem insertOne_val (m : M) : (insertOne M m).val = 1 ⊗ₜ[S₀] m := rfl

theorem insert_collapse (x : k[X] ⊗[S₀] M) :
    (insertOne M (collapse M x)).val = projector p (canonical M) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul a m =>
    rw [collapse_tmul, insertOne_val, projector_tmul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Subalgebra.smul_def, smul_eq_mul, mul_one]
    rfl

def baseEquiv : M ≃ₗ[S₀] invariant (extendObj M) where
  __ := insertOne M
  invFun x := collapse M x.val
  left_inv m := by
    change collapse M (1 ⊗ₜ[S₀] m) = m
    rw [collapse_tmul, baseProjection_one, one_smul]
  right_inv x := Subtype.ext ((insert_collapse M x.val).trans
    (fixes p (canonical M) x.val x.property))

theorem baseEquiv_val (m : M) : (baseEquiv M m).val = 1 ⊗ₜ[S₀] m := rfl

variable (k p)

def unitIso : 𝟭 (ModuleCat.{u} (scalars k p)) ≅ extend k p ⋙ fixed k p :=
  NatIso.ofComponents (fun M => (baseEquiv M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact Subtype.ext (AlgebraTensorModule.lTensor_tmul (A := k[X]) f.hom (1 : k[X]) m).symm)

end
end GLCAffineCartier
