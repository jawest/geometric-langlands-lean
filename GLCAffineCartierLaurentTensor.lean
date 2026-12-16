import GLCAffineCartierScalar

/-!
# An actual Laurent tensor model for the punctured functor

The alias for the downstairs Laurent ring keeps its scalar action by
substitution distinct from ordinary multiplication on the upstairs ring.
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable (k : Type u) [Field k] (p : ℕ)

def LaurentBase (_p : ℕ) := AwayX k

variable {k}
local notation "B" => AwayX k
local notation "B₀" => LaurentBase k p
local notation "j" => algebraMap k[X] (AwayX k)
local notation "Sₓ" => Submonoid.powers (X : k[X])

instance baseRing : CommRing B₀ := inferInstanceAs (CommRing B)

def forgetBase : B₀ ≃+* B := RingEquiv.refl B

instance baseAlgebra : Algebra B₀ B :=
  ((substitute k p).comp (forgetBase p).toRingHom).toAlgebra

theorem baseAlgebra_apply (b : B₀) : algebraMap B₀ B b = substitute k p (forgetBase p b) := rfl

variable (N : (downstairs k).FullSubcategory)

def baseAction : Module B₀ N.obj := by
  let i : Module.End k[X] N.obj := LinearMap.id
  letI : IsLocalizedModule Sₓ i := N.property
  exact IsLocalizedModule.module (A := B) Sₓ i

attribute [local instance] baseAction

theorem baseAction_apply (b : B₀) (x : N.obj) :
    b • x = act N.property (forgetBase p b) x := rfl

variable [CharP k p] [NeZero p]
local notation "G" => CategoryTheory.Equivalence.functor (onOpen k p)
local notation "R₀" => CategoryTheory.Equivalence.functor (rebase k p)
local notation "S₀" => scalars k p

def pullAction : Module B ((G).obj N).obj.carrier := by
  let i : Module.End k[X] ((G).obj N).obj.carrier := LinearMap.id
  letI : IsLocalizedModule Sₓ i := ((G).obj N).property
  exact IsLocalizedModule.module (A := B) Sₓ i

attribute [local instance] pullAction

private def multiplyUnit : B →+ (N.obj →+ ((G).obj N).obj.carrier) where
  toFun b := (act ((G).obj N).property b).toAddMonoidHom.comp (unitValue p N)
  map_zero' := by rw [map_zero]; rfl
  map_add' b c := by rw [map_add]; rfl

/-- The multiplication map on Laurent tensors, balanced for substitution. -/
def fromLaurent : B ⊗[B₀] N.obj →+ ((G).obj N).obj.carrier :=
  TensorProduct.liftAddHom (multiplyUnit p N) (by
    intro a b m
    change act ((G).obj N).property (a • b) (unitValue p N m) =
      act ((G).obj N).property b (unitValue p N (a • m))
    rw [Algebra.smul_def, baseAlgebra_apply, baseAction_apply, unit_scalar,
      mul_comm, act_mul])

theorem fromLaurent_tmul (b : B) (m : N.obj) :
    fromLaurent p N (b ⊗ₜ[B₀] m) = act ((G).obj N).property b (unitValue p N m) := rfl

private def putPolynomial : k[X] →+ ((R₀).obj N.obj →+ B ⊗[B₀] N.obj) where
  toFun a := {
    toFun := fun m => j a ⊗ₜ[B₀] (show N.obj from m)
    map_zero' := TensorProduct.tmul_zero _ _
    map_add' := fun _ _ => TensorProduct.tmul_add _ _ _ }
  map_zero' := by
    ext m
    change j 0 ⊗ₜ[B₀] (show N.obj from m) = 0
    rw [map_zero, zero_tmul]
  map_add' := by
    intro a b
    ext m
    change j (a + b) ⊗ₜ[B₀] (show N.obj from m) = _
    rw [map_add, add_tmul]
    rfl

def toLaurent : ((G).obj N).obj.carrier →+ B ⊗[B₀] N.obj :=
  TensorProduct.liftAddHom (putPolynomial p N) (by
    intro r a m
    obtain ⟨c, rfl⟩ := (coordinates k p).surjective r
    change j (expand k p c * a) ⊗ₜ[B₀] (show N.obj from m) =
      j a ⊗ₜ[B₀] ((coordinates k p).symm (coordinates k p c) • (show N.obj from m))
    have h := TensorProduct.smul_tmul (R := B₀) ((forgetBase p).symm (j c))
      (j a) (show N.obj from m)
    rw [Algebra.smul_def, baseAlgebra_apply, baseAction_apply, RingEquiv.apply_symm_apply,
      substitute_polynomial, act_polynomial] at h
    rw [AlgEquiv.symm_apply_apply, map_mul]
    exact h)

theorem toLaurent_tmul (a : k[X]) (m : (R₀).obj N.obj) :
    toLaurent p N (a ⊗ₜ[S₀] m) = j a ⊗ₜ[B₀] (show N.obj from m) := rfl


private theorem toLaurent_scalar (a : k[X]) (z : ((G).obj N).obj.carrier) :
    toLaurent p N (a • z) = j a • toLaurent p N z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul c m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, toLaurent_tmul, toLaurent_tmul,
      map_mul, TensorProduct.smul_tmul', smul_eq_mul]

private theorem left (z : B ⊗[B₀] N.obj) : toLaurent p N (fromLaurent p N z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b m =>
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) b
    have u := IsLocalization.Away.algebraMap_pow_isUnit (S := B) (X : k[X]) n
    rw [← map_pow] at u
    rw [← map_pow, mul_comm] at e
    apply u.smul_bijective.1
    dsimp only
    rw [fromLaurent_tmul, ← toLaurent_scalar, ← act_polynomial ((G).obj N).property,
      ← act_mul, e, act_polynomial, toLaurent_scalar, TensorProduct.smul_tmul', smul_eq_mul, e]
    change j a • toLaurent p N ((1 : k[X]) ⊗ₜ[S₀] (show (R₀).obj N.obj from m)) = _
    rw [toLaurent_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem right (z : ((G).obj N).obj.carrier) : fromLaurent p N (toLaurent p N z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a m =>
    rw [toLaurent_tmul, fromLaurent_tmul, act_polynomial]
    change a • ((1 : k[X]) ⊗ₜ[S₀] m) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The punctured Cartier extension really is B ⊗_{B₀} N. -/
def laurentTensorEquiv : B ⊗[B₀] N.obj ≃ₗ[B] ((G).obj N).obj.carrier where
  __ := fromLaurent p N
  invFun := toLaurent p N
  left_inv := left p N
  right_inv := right p N
  map_smul' := by
    intro b z
    change fromLaurent p N (b • z) = act ((G).obj N).property b (fromLaurent p N z)
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, map_zero]
    | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]
    | tmul c m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, fromLaurent_tmul, fromLaurent_tmul, act_mul]

theorem laurentTensor_tmul (b : B) (m : N.obj) :
    laurentTensorEquiv p N (b ⊗ₜ[B₀] m) = act ((G).obj N).property b (unitValue p N m) := rfl

theorem laurentTensor_derivative (b : B) (m : N.obj) :
    ((G).obj N).obj.conn.op (laurentTensorEquiv p N (b ⊗ₜ[B₀] m)) =
      laurentTensorEquiv p N (derivAwayX k b ⊗ₜ[B₀] m) := by
  rw [laurentTensor_tmul, act_leibniz, unit_horizontal, map_zero, add_zero, laurentTensor_tmul]

end
end GLCAffineCartier.Punctured
