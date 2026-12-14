import GLCRankOneFramedObject

/-!
# Products of affine rank-one cocycles and their invariant modules

Multiplication in the cover ring induces the tensor comparison over the
base. After faithfully flat extension it is the multiplication of two
free rank-one modules, in the specified frames.
-/

open TensorProduct GLCRankOneUnitCocycle
open GLCAmitsurCoaction (invariants)
open GLCAmitsurEffective (recover recover_tmul)
namespace GLCRankOneTensor
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable (U V : Cocycle A B)
local notation "C" => (B ⊗[A] B)
local notation "I[" S "]" => invariants A B B (datum A B S)
local notation "rec[" S "]" => recover A B B (datum A B S)

def product : Cocycle A B where
  coeff := U.coeff * V.coeff
  normalized := by simp only [Units.val_mul, map_mul, U.normalized, V.normalized, mul_one]
  cocycle := by
    simp only [Units.val_mul, map_mul]
    calc
      _ = (face12 A B (U.coeff : C) * face23 A B (U.coeff : C)) *
          (face12 A B (V.coeff : C) * face23 A B (V.coeff : C)) := by ac_rfl
      _ = _ := by rw [U.cocycle, V.cocycle]

local notation "P" => product A B U V

@[simp] theorem product_coeff : ((P).coeff : C) = (U.coeff : C) * (V.coeff : C) := rfl

/-- Multiplication on the actual invariant submodules takes values in the product cocycle. -/
def invariantProduct (m : I[U]) (n : I[V]) : I[P] :=
  ⟨m.val * n.val, by
    have hm : (datum A B U).rho m.val = (1 : B) ⊗ₜ[A] m.val := m.property
    have hn : (datum A B V).rho n.val = (1 : B) ⊗ₜ[A] n.val := n.property
    rw [datum_rho] at hm hn
    change (datum A B P).rho (m.val * n.val) = (1 : B) ⊗ₜ[A] (m.val * n.val)
    rw [datum_rho, product_coeff]
    calc
      _ = ((m.val ⊗ₜ[A] (1 : B)) * (U.coeff : C)) *
          ((n.val ⊗ₜ[A] (1 : B)) * (V.coeff : C)) := by
        rw [← mul_mul_mul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = _ := by rw [hm, hn, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩

@[simp] theorem invariantProduct_val (m : I[U]) (n : I[V]) :
    (invariantProduct A B U V m n).val = m.val * n.val := rfl

def tensorMap : I[U] ⊗[A] I[V] →ₗ[A] I[P] :=
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := invariantProduct A B U V m
          map_add' := fun n n' => Subtype.ext (mul_add m.val n.val n'.val)
          map_smul' := fun a n => Subtype.ext (by
            change m.val * (a • n.val) = a • (m.val * n.val)
            rw [Algebra.smul_def, Algebra.smul_def]
            ac_rfl) }
      map_add' := fun m m' => LinearMap.ext fun n => Subtype.ext (add_mul m.val m'.val n.val)
      map_smul' := fun a m => LinearMap.ext fun n => Subtype.ext (by
        change (a • m.val) * n.val = a • (m.val * n.val)
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) }

@[simp] theorem tensorMap_tmul (m : I[U]) (n : I[V]) :
    tensorMap A B U V (m ⊗ₜ[A] n) = invariantProduct A B U V m n := rfl

variable [Module.FaithfullyFlat A B]

/-- The comparison upstairs identifies the tensor product with the cover ring. -/
def upstairs : (B ⊗[A] (I[U] ⊗[A] I[V])) ≃ₗ[B] B :=
  (GLCAffinePairing.tensorCompare A B I[U] I[V]).symm.trans
    ((TensorProduct.congr rec[U] rec[V]).trans (TensorProduct.lid B B))

theorem recover_tensorMap (x : B ⊗[A] (I[U] ⊗[A] I[V])) :
    rec[P] (GLCAmitsurHom.extend A B (I[U] ⊗[A] I[V]) I[P] (tensorMap A B U V) x) = upstairs A B U V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul m n =>
      simp only [GLCAmitsurHom.extend_tmul, tensorMap_tmul, recover_tmul,
        invariantProduct_val, upstairs, LinearEquiv.trans_apply,
        GLCAffinePairing.tensorCompare_symm_tmul, TensorProduct.congr_tmul,
        TensorProduct.lid_tmul, smul_eq_mul, one_mul, mul_assoc]

theorem tensorMap_bijective : Function.Bijective (tensorMap A B U V) := by
  apply (GLCAmitsurIso.bijective_extend_iff A B (I[U] ⊗[A] I[V]) I[P] (tensorMap A B U V)).mp
  apply ((rec[P]).bijective.of_comp_iff' (GLCAmitsurHom.extend A B (I[U] ⊗[A] I[V]) I[P] (tensorMap A B U V))).mp
  have h : rec[P] ∘ GLCAmitsurHom.extend A B (I[U] ⊗[A] I[V]) I[P] (tensorMap A B U V) =
      upstairs A B U V := funext (recover_tensorMap A B U V)
  rw [h]
  exact (upstairs A B U V).bijective

/-- Effective descent identifies the tensor product with the product cocycle. -/
def tensorIso : I[U] ⊗[A] I[V] ≃ₗ[A] I[P] :=
  LinearEquiv.ofBijective (tensorMap A B U V) (tensorMap_bijective A B U V)

@[simp] theorem tensorIso_tmul (m : I[U]) (n : I[V]) :
    tensorIso A B U V (m ⊗ₜ[A] n) = invariantProduct A B U V m n := tensorMap_tmul A B U V m n

end
end GLCRankOneTensor
