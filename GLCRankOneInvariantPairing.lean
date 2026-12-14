import GLCRankOneOpen
import GLCAmitsurEffective
import GLCAmitsur

/-!
# Multiplication of invariants for inverse affine rank-one coactions

Two given coactions on B whose overlap coefficients multiply to 1
supply a compatible perfect pairing on the reconstructed extensions.
This starts from coactions; it does not construct them from arbitrary
unit Čech cocycles or identify pullback sheaves.
-/

open TensorProduct GLCAffinePairing
open GLCAmitsurCoaction (Datum invariants)
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCRankOneInvariantPairing

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

local notation "C" => (B ⊗[A] B)
variable (D D' : Datum A B B)

local notation "M" => invariants A B B D
local notation "N" => invariants A B B D'

/-- The coefficient of a coaction on one copy of B is its value on 1. -/
theorem rho_mul_coefficient (b : B) :
    D.rho b = (b ⊗ₜ[A] (1 : B)) * D.rho 1 := by
  calc
    D.rho b = D.rho (b • (1 : B)) := by rw [smul_eq_mul, mul_one]
    _ = b • D.rho 1 := D.rho.map_smul b 1
    _ = _ := by
      rw [Algebra.smul_def]
      rfl

/-- Multiplication of invariants with inverse overlap coefficients equalizes the scalar faces. -/
theorem product_equalizes (h : D.rho 1 * D'.rho 1 = (1 : C)) (m : M) (n : N) :
    (1 : B) ⊗ₜ[A] (m.val * n.val) = (m.val * n.val) ⊗ₜ[A] (1 : B) := by
  have hm : D.rho m.val = (1 : B) ⊗ₜ[A] m.val := m.property
  have hn : D'.rho n.val = (1 : B) ⊗ₜ[A] n.val := n.property
  rw [rho_mul_coefficient A B D] at hm
  rw [rho_mul_coefficient A B D'] at hn
  calc
    (1 : B) ⊗ₜ[A] (m.val * n.val) =
        ((1 : B) ⊗ₜ[A] m.val) * ((1 : B) ⊗ₜ[A] n.val) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    _ = ((m.val ⊗ₜ[A] (1 : B)) * D.rho 1) * ((n.val ⊗ₜ[A] (1 : B)) * D'.rho 1) :=
      congrArg₂ (· * ·) hm.symm hn.symm
    _ = ((m.val ⊗ₜ[A] (1 : B)) * (n.val ⊗ₜ[A] (1 : B))) *
          (D.rho 1 * D'.rho 1) := by ac_rfl
    _ = _ := by rw [h, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable [Module.FaithfullyFlat A B]

/-- The product of two such invariant sections descends to a unique scalar. -/
theorem existsUnique_product (h : D.rho 1 * D'.rho 1 = (1 : C)) (m : M) (n : N) :
    ∃! a : A, algebraMap A B a = m.val * n.val :=
  (GLCAmitsur.equalizer A B (m.val * n.val)).mp (product_equalizes A B D D' h m n)

/-- Recover both modules and then multiply in B. -/
def multiplicationPairing : ((B ⊗[A] M) ⊗[B] (B ⊗[A] N)) ≃ₗ[B] B :=
  (TensorProduct.congr (GLCAmitsurEffective.recover A B B D)
    (GLCAmitsurEffective.recover A B B D')).trans (TensorProduct.lid B B)

@[simp] theorem multiplicationPairing_tmul (b c : B) (m : M) (n : N) :
    multiplicationPairing A B D D' ((b ⊗ₜ[A] m) ⊗ₜ[B] (c ⊗ₜ[A] n)) =
      (b * c) * (m.val * n.val) := by
  simp only [multiplicationPairing, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    GLCAmitsurEffective.recover_tmul, TensorProduct.lid_tmul, smul_eq_mul]
  ac_rfl

private theorem normalized_unit_tmul (m : M) (n : N) (a : A)
    (ha : algebraMap A B a = m.val * n.val) :
    normalize A B M N (multiplicationPairing A B D D').toLinearMap
      ((1 : B) ⊗ₜ[A] (m ⊗ₜ[A] n)) = (1 : B) ⊗ₜ[A] a := by
  apply (AlgebraTensorModule.rid A B B).injective
  unfold GLCAffinePairing.normalize
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorCompare_symm_tmul, multiplicationPairing_tmul, LinearEquiv.apply_symm_apply,
    AlgebraTensorModule.rid_tmul, one_mul]
  exact ha.symm.trans (Algebra.algebraMap_eq_smul_one a)

/-- A perfect multiplication pairing for inverse coactions satisfies the
Amitsur compatibility condition after normalization. -/
theorem multiplicationPairing_compatible (h : D.rho 1 * D'.rho 1 = (1 : C)) :
    Compatible A B M N (multiplicationPairing A B D D').toLinearMap := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    obtain ⟨a, ha, _⟩ := existsUnique_product A B D D' h m n
    rw [GLCAmitsurModule.unit_apply, normalized_unit_tmul A B D D' m n a ha]
    rfl

/-- Inverse affine coactions give a principal-open rank-one cover of the
first invariant module. -/
theorem invariant_chart_cover (h : D.rho 1 * D'.rho 1 = (1 : C)) :
    ∃ (k : ℕ) (s : Fin k → A), (∑ i, s i) = 1 ∧
      ∀ i, Nonempty ((Localization.Away (s i) ⊗[A] M) ≃ₗ[Localization.Away (s i)]
        Localization.Away (s i)) :=
  GLCRankOneOpen.exists_chart_cover_of_compatible A M N B
    (multiplicationPairing A B D D').toLinearMap
    (multiplicationPairing_compatible A B D D' h) (multiplicationPairing A B D D').bijective

end
end GLCRankOneInvariantPairing
