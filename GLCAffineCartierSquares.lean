import GLCAffineCartierOverlap

/-!
# The Cartier counit on inverted charts and the regular Laurent example
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {p : ℕ}
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "σ" => inversion k
local notation "A₁" => ObjectProperty.FullSubcategory (upstairs k p)
variable [CharP k p] [NeZero p]
local notation "E₀" => equivalence k p
local notation "F" => CategoryTheory.Equivalence.functor (onOpen k p)
local notation "H" => CategoryTheory.Equivalence.inverse (onOpen k p)
local notation "S₀" => scalars k p
local notation "R₀" => CategoryTheory.Equivalence.functor (rebase k p)

/-- The restricted counit on sections. -/
def evaluate (P : A₁) : ((F).obj ((H).obj P)).obj.carrier →+ P.obj.carrier :=
  ((upstairs k p).ι.map ((onOpen k p).counit.app P)).hom.toAddMonoidHom

theorem evaluate_tmul (P : A₁) (a : k[X]) (m : (R₀).obj ((H).obj P).obj) :
    evaluate P (a ⊗ₜ[S₀] m) = a • inclusion P m :=
  counit_apply k p P.obj a m

theorem evaluate_scalar (P : A₁) (b : B) (x : ((F).obj ((H).obj P)).obj.carrier) :
    evaluate P (act ((F).obj ((H).obj P)).property b x) = act P.property b (evaluate P x) := by
  apply move_scalar _ _ (RingHom.id B) _ _ b x
  intro a m
  rw [RingHom.id_apply, act_polynomial]
  exact map_smul ((E₀).counit.app P.obj).hom a m

theorem evaluate_unit (P : A₁) (m : ((H).obj P).obj) :
    evaluate P (unitValue p ((H).obj P) m) = inclusion P m := by
  change evaluate P ((1 : k[X]) ⊗ₜ[S₀] (show (R₀).obj ((H).obj P).obj from m)) = _
  rw [evaluate_tmul, one_smul]

/-- Recovering sections commutes with the inversion transition induced
on the kernel. The top map here is the balanced tensor construction. -/
theorem counit_square {P Q : A₁} (g : DifferentialChange P Q)
    (x : ((F).obj ((H).obj P)).obj.carrier) :
    evaluate Q ((extendChange p (horizontalChange g)).hom x) = g.hom (evaluate P x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a m =>
    change evaluate Q (tensorChange p (horizontalChange g) (a ⊗ₜ[S₀] m)) = _
    rw [tensorChange_tmul, evaluate_scalar, evaluate_unit, evaluate_tmul, g.scalar]
    rfl

theorem horizontal_leftInverse {P Q : A₁} (g : DifferentialChange P Q)
    (g' : DifferentialChange Q P) (h : Function.LeftInverse g'.hom g.hom) :
    Function.LeftInverse (horizontalChange g').hom (horizontalChange g).hom :=
  fun x => Subtype.ext (h (inclusion P x))

variable (k p)

omit [CharP k p] [NeZero p] in
theorem act_regular (h : Local k B) (b x : B) : act h b x = b * x := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) b
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := B) (X : k[X]) n).mul_right_inj.mp
  rw [← mul_assoc _ b, mul_comm _ b, e, ← map_pow, ← Algebra.smul_def,
    ← act_polynomial h, ← act_mul, mul_comm _ b, map_pow, e, act_polynomial, Algebra.smul_def]

def regularChange : Change (baseLaurent k) (baseLaurent k) where
  hom := (σ).toAddMonoidHom
  scalar a x := by
    change σ (a • (show B from x)) = act (baseLaurent k).property (σ (j a)) (σ x)
    rw [Algebra.smul_def, map_mul]
    exact (act_regular k _ _ _).symm

def regularDifferentialChange : DifferentialChange (laurent k p) (laurent k p) where
  hom := (σ).toAddMonoidHom
  scalar a x := (regularChange k).scalar a x
  chain x := by
    change σ (derivAwayX k x) = (-(X : k[X]) ^ 2) • derivAwayX k (σ x)
    rw [inversion_derivative, Algebra.smul_def, map_neg, map_pow]

/-- For the regular line the horizontal comparison is the substitution
square on actual Laurent elements. -/
theorem regular_horizontal_square (x : B) :
    let i := (downstairs k).ι.map (intoHorizontals k p)
    (horizontalChange (regularDifferentialChange k p)).hom (i x) =
      i ((regularChange k).hom x) :=
  Subtype.ext (inversion_substitute k p x)

end
end GLCAffineCartier.Punctured
