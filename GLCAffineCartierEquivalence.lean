import GLCAffineCartierCounit

/-!
# One-variable affine Cartier equivalence

The downstairs polynomial ring is written k[X] in Lean. Its variable Y
acts as X^p upstairs. This is the coefficient-preserving map over k.
The statement is specific to polynomial modules in one coordinate.
-/

open CategoryTheory Polynomial TensorProduct GLCAffineTaylor
namespace GLCAffineCartier
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "S₀" => scalars k p

/-- The triangle on scalar extension, checked on the actual tensor product. -/
theorem triangle (M : ModuleCat.{u} (scalars k p)) (x : k[X] ⊗[S₀] M) :
    recover (extendObj M)
      (AlgebraTensorModule.lTensor k[X] k[X] (baseEquiv M).toLinearMap x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [AlgebraTensorModule.lTensor_tmul, recover_tmul, LinearEquiv.coe_coe, baseEquiv_val]
    change a • ((1 : k[X]) ⊗ₜ[S₀] m) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (k p)

/-- First use the subalgebra k[X^p] literally. -/
def imageEquivalence : ModuleCat.{u} (scalars k p) ≌ Differential k p where
  functor := extend k p
  inverse := fixed k p
  unitIso := unitIso k p
  counitIso := counitIso k p
  functor_unitIso_comp M := HorizontalHom.ext (LinearMap.ext (triangle M))

/-- Identify k[Y] with that subalgebra by expansion, without acting on coefficients. -/
def coordinates : k[X] ≃ₐ[k] scalars k p :=
  AlgEquiv.ofInjective (expand k p) (expand_injective (NeZero.pos p))

omit [CharP k p] in
theorem coordinates_X : (coordinates k p X : k[X]) = X ^ p := expand_X p

omit [CharP k p] in
theorem coordinates_C (a : k) : (coordinates k p (C a) : k[X]) = C a := expand_C p a

/-- Transport the base module structure from k[Y] to the image of expansion. -/
def rebase : ModuleCat.{u} k[X] ≌ ModuleCat.{u} (scalars k p) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (coordinates k p).toRingEquiv).symm

/-- Equivalence for the affine line over k, with horizontal morphisms upstairs. -/
def equivalence : ModuleCat.{u} k[X] ≌ Differential k p :=
  (rebase k p).trans (imageEquivalence k p)

theorem unit_apply (M : ModuleCat.{u} k[X]) (m : M) :
    (((equivalence k p).unit.app M m) : invariant (extendObj ((rebase k p).functor.obj M))).val =
      (1 : k[X]) ⊗ₜ[S₀] (show (rebase k p).functor.obj M from m) := rfl

theorem counit_apply (P : Differential k p) (a : k[X]) (x : invariant P) :
    ((equivalence k p).counit.app P).hom
      (a ⊗ₜ[S₀] (show (rebase k p).functor.obj ((equivalence k p).inverse.obj P) from x)) =
        a • x.val := by
  change recover P (AlgebraTensorModule.lTensor k[X] k[X]
    ((rebase k p).counit.app (base P)).hom (a ⊗ₜ[S₀] _)) = _
  rw [AlgebraTensorModule.lTensor_tmul, recover_tmul]
  rfl

/-- On invariants the action of the downstairs variable is multiplication by X^p. -/
theorem variable_action (P : Differential k p) (x : (equivalence k p).inverse.obj P) :
    (show invariant P from (X : k[X]) • x).val =
      (X : k[X]) ^ p • (show invariant P from x).val := by
  change (coordinates k p X : k[X]) • (show invariant P from x).val = _
  rw [coordinates_X]

def horizontalHomEquiv (M N : ModuleCat.{u} k[X]) :
    (M ⟶ N) ≃ HorizontalHom ((equivalence k p).functor.obj M)
      ((equivalence k p).functor.obj N) :=
  (equivalence k p).fullyFaithfulFunctor.homEquiv (X := M) (Y := N)

theorem horizontalHomEquiv_tmul {M N : ModuleCat.{u} k[X]} (f : M ⟶ N)
    (a : k[X]) (m : (rebase k p).functor.obj M) :
    (horizontalHomEquiv k p M N f).hom (a ⊗ₜ[S₀] m) =
      a ⊗ₜ[S₀] ((rebase k p).functor.map f) m :=
  AlgebraTensorModule.lTensor_tmul _ _ _

/-- Restrict a horizontal map to kernels and identify both kernels by insertion of 1. -/
theorem horizontalHomEquiv_symm {M N : ModuleCat.{u} k[X]}
    (f : HorizontalHom ((equivalence k p).functor.obj M) ((equivalence k p).functor.obj N)) :
    (horizontalHomEquiv k p M N).symm f =
      (equivalence k p).unit.app M ≫ (equivalence k p).inverse.map f ≫
        (equivalence k p).unitIso.inv.app N := rfl

end
end GLCAffineCartier
