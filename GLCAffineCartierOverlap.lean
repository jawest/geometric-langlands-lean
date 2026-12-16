import GLCAffineCartierTransition

/-!
# Extending an inversion transition through the Cartier tensor product

For a downstairs transition f the formula on pure tensors is
a ⊗ m ↦ a(X⁻¹) • (1 ⊗ f m). The coefficient a(X⁻¹) acts using localization.
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {p : ℕ}
local notation "j" => algebraMap k[X] (AwayX k)
local notation "σ" => inversion k
variable [CharP k p] [NeZero p]
local notation "E₀" => equivalence k p
local notation "F" => CategoryTheory.Equivalence.functor (onOpen k p)
local notation "S₀" => scalars k p
local notation "R₀" => CategoryTheory.Equivalence.functor (rebase k p)
variable (p) {M N : (downstairs k).FullSubcategory} (f : Change M N)

private def pair : k[X] →+ ((R₀).obj M.obj →+ ((F).obj N).obj.carrier) where
  toFun a := {
    toFun := fun m => act ((F).obj N).property (σ (j a)) (unitValue p N (f.hom m))
    map_zero' := by
      change act _ _ (unitValue p N (f.hom 0)) = 0
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro m n
      change act _ _ (unitValue p N (f.hom ((show M.obj from m) + (show M.obj from n)))) = _
      rw [map_add, map_add, map_add] }
  map_zero' := by
    ext m
    change act _ (σ (j 0)) _ = 0
    rw [map_zero, map_zero, map_zero]; rfl
  map_add' := by
    intro a b
    ext m
    change act _ (σ (j (a + b))) _ = _
    rw [map_add, map_add, map_add]; rfl

private theorem balanced (r : S₀) (a : k[X]) (m : (R₀).obj M.obj) :
    pair p f (r • a) m = pair p f a (r • m) := by
  obtain ⟨b, rfl⟩ := (coordinates k p).surjective r
  change act ((F).obj N).property (σ (j (expand k p b * a))) (unitValue p N (f.hom m)) =
    act ((F).obj N).property (σ (j a)) (unitValue p N (f.hom
      ((coordinates k p).symm (coordinates k p b) • (show M.obj from m))))
  rw [AlgEquiv.symm_apply_apply, f.scalar, unit_scalar, ← inversion_substitute,
    substitute_polynomial, ← act_mul, mul_comm (expand k p b), map_mul, map_mul]

def tensorChange : ((F).obj M).obj.carrier →+ ((F).obj N).obj.carrier :=
  TensorProduct.liftAddHom (pair p f) (balanced p f)

theorem tensorChange_tmul (a : k[X]) (m : (R₀).obj M.obj) :
    tensorChange p f (a ⊗ₜ[S₀] m) =
      act ((F).obj N).property (σ (j a)) (unitValue p N (f.hom m)) := rfl

/-- The tensor map is compatible with both the inverted scalar action and
the actual canonical derivative, including on nonhorizontal inputs. -/
def extendChange : DifferentialChange ((F).obj M) ((F).obj N) where
  hom := tensorChange p f
  scalar := by
    intro b x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, map_zero]
    | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]
    | tmul a m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, tensorChange_tmul, tensorChange_tmul,
        map_mul, map_mul, act_mul]
  chain := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, smul_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, smul_add, hx, hy]
    | tmul a m =>
      change tensorChange p f (derivative a ⊗ₜ[S₀] m) = _
      rw [tensorChange_tmul, tensorChange_tmul, act_leibniz, unit_horizontal, map_zero,
        add_zero, ← derivAwayX_apply_polynomial, inversion_derivative,
        ← map_pow, ← map_neg, act_mul, act_polynomial]

theorem unit_square (x : M.obj) :
    (extendChange p f).hom (unitValue p M x) = unitValue p N (f.hom x) := by
  change tensorChange p f ((1 : k[X]) ⊗ₜ[S₀] (show (R₀).obj M.obj from x)) = _
  rw [tensorChange_tmul, map_one, map_one, map_one]
  rfl

theorem unit_square_horizontal (x : M.obj) :
    (horizontalChange (extendChange p f)).hom ((E₀).unit.app M.obj x) =
      (E₀).unit.app N.obj (f.hom x) :=
  Subtype.ext (unit_square p f x)

/-- Inverse transitions downstairs extend to inverse transitions upstairs. -/
theorem extend_leftInverse (g : Change N M) (hg : Function.LeftInverse g.hom f.hom) :
    Function.LeftInverse (extendChange p g).hom (extendChange p f).hom := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a m =>
    change (extendChange p g).hom (tensorChange p f (a ⊗ₜ[S₀] m)) = _
    rw [tensorChange_tmul, differentialChange_laurent, unit_square, hg m,
      inversion_involutive, act_polynomial]
    change a • ((1 : k[X]) ⊗ₜ[S₀] m) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end
end GLCAffineCartier.Punctured
