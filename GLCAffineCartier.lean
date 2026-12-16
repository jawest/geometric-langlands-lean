import GLCAffineTaylorDecomposition
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The affine line with a connection of zero p-th iterate

Take k[X]-modules with a Leibniz operator along d/dX. Morphisms are
k[X]-linear maps intertwining the operators. Scalar extension from the
image of Y ↦ X^p carries the derivative in the polynomial factor.
-/

open CategoryTheory Polynomial TensorProduct GLCAmitsurConnection GLCAffineTaylor
namespace GLCAffineCartier
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

/-- A module with a connection in one coordinate, killed by its p-th iterate. -/
structure Differential (k : Type u) [Field k] (p : ℕ) where
  carrier : Type u
  [group : AddCommGroup carrier]
  [modk : Module k carrier]
  [modX : Module k[X] carrier]
  [tower : IsScalarTower k k[X] carrier]
  conn : Connection (derivative' (R := k)) carrier
  nil : ∀ m, conn.op^[p] m = 0

attribute [instance] Differential.group Differential.modk Differential.modX Differential.tower

variable {k : Type u} [Field k] {p : ℕ}

@[ext] structure HorizontalHom (P Q : Differential k p) where
  hom : P.carrier →ₗ[k[X]] Q.carrier
  comm : Function.Semiconj hom P.conn.op Q.conn.op

instance differentialCategory : Category (Differential k p) where
  Hom := HorizontalHom
  id _ := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x =>
    (congrArg g.hom (f.comm x)).trans (g.comm _)⟩

variable [CharP k p]
local notation "S₀" => scalars k p
local notation "d₀" => regular (derivative' (R := k))

abbrev invariant (P : Differential k p) := horizontals p P.conn

def invariantMap {P Q : Differential k p} (f : HorizontalHom P Q) :
    invariant P →ₗ[S₀] invariant Q where
  toFun x := ⟨f.hom x.val, by
    rw [mem_horizontals, ← f.comm x.val, (mem_horizontals p P.conn _).mp x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add f.hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul f.hom (a : k[X]) x.val)

variable (k p)

/-- Take the actual kernel and restrict each horizontal morphism. -/
def fixed : Differential k p ⥤ ModuleCat.{u} (scalars k p) where
  obj P := ModuleCat.of (scalars k p) (invariant P)
  map f := ModuleCat.ofHom (invariantMap f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k p} (M : ModuleCat.{u} (scalars k p))

/-- The derivative kills the base, so differentiation of the left factor
is balanced over k[X^p]. -/
def canonical : Connection (derivative' (R := k)) (k[X] ⊗[S₀] M) where
  op := (TensorProduct.map (operator p d₀) (LinearMap.id (R := S₀) (M := M))).restrictScalars k
  leibniz := by
    intro a x
    change TensorProduct.map (operator p d₀) (LinearMap.id (R := S₀) (M := M)) (a • x) =
      derivative a • x + a • TensorProduct.map (operator p d₀) (LinearMap.id (R := S₀) (M := M)) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, add_add_add_comm]
    | tmul b m =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      change derivative (a * b) ⊗ₜ[S₀] m =
        (derivative a * b) ⊗ₜ[S₀] m + (a * derivative b) ⊗ₜ[S₀] m
      rw [derivative_mul, add_tmul]

theorem canonical_tmul (a : k[X]) (m : M) :
    (canonical M).op (a ⊗ₜ[S₀] m) = derivative a ⊗ₜ[S₀] m := rfl

theorem iterate_tmul (a : k[X]) (m : M) (i : ℕ) :
    (canonical M).op^[i] (a ⊗ₜ[S₀] m) = (d₀).op^[i] a ⊗ₜ[S₀] m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, canonical_tmul, Function.iterate_succ_apply']
    rfl

variable [NeZero p]

theorem canonical_nil (x : k[X] ⊗[S₀] M) : (canonical M).op^[p] x = 0 := by
  have add (a b : k[X] ⊗[S₀] M) (n : ℕ) : (canonical M).op^[n] (a + b) =
      (canonical M).op^[n] a + (canonical M).op^[n] b := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  induction x using TensorProduct.induction_on with
  | zero => exact (Module.End.pow_apply (canonical M).op p 0).symm.trans (map_zero _)
  | add x y hx hy => rw [add, hx, hy, zero_add]
  | tmul a m => rw [iterate_tmul, regular_nilpotent, zero_tmul]

def extendObj : Differential k p :=
  { carrier := k[X] ⊗[S₀] M
    conn := canonical M
    nil := canonical_nil M }

variable {M} {N : ModuleCat.{u} (scalars k p)}

def extendMap (f : M ⟶ N) : HorizontalHom (extendObj M) (extendObj N) where
  hom := AlgebraTensorModule.lTensor k[X] k[X] f.hom
  comm := by
    intro x
    change AlgebraTensorModule.lTensor k[X] k[X] f.hom ((canonical M).op x) =
      (canonical N).op (AlgebraTensorModule.lTensor k[X] k[X] f.hom x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m => rw [canonical_tmul, AlgebraTensorModule.lTensor_tmul,
        AlgebraTensorModule.lTensor_tmul, canonical_tmul]

variable (k p)

/-- Scalar extension with the canonical derivative connection. -/
def extend : ModuleCat.{u} (scalars k p) ⥤ Differential k p where
  obj M := extendObj (k := k) (p := p) M
  map {M N} f := extendMap (k := k) (p := p) (M := M) (N := N) f
  map_id M := by
    apply HorizontalHom.ext
    exact AlgebraTensorModule.lTensor_id (R := scalars k p) (A := k[X]) (M := k[X]) (N := M)
  map_comp f g := by
    apply HorizontalHom.ext
    exact AlgebraTensorModule.lTensor_comp (A := k[X]) (M := k[X]) g.hom f.hom

end
end GLCAffineCartier
