import GLCAffinePairing
import GLCAffineFiniteProjective

/-!
# Base change and reflection of the contraction identity

Scalar extension commutes with the contraction of a coevaluation
tensor against its pairing. Faithfully flat extension therefore
reflects the identity contraction and the resulting finite free split.
-/

open TensorProduct GLCAffinePairing GLCAffineFiniteProjective
set_option warningAsError true
set_option maxHeartbeats 900000

namespace GLCFaithfulContraction

noncomputable section
universe u v w z
variable (A : Type u) (B : Type v) (M : Type w) (N : Type z)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

local notation "E[" X "]" => (B ⊗[A] X)

/-- Transport a coevaluation tensor using the unit and tensor comparison maps. -/
def extendCoevaluation (e : M ⊗[A] N) : E[M] ⊗[B] E[N] :=
  (tensorCompare A B M N).symm ((1 : B) ⊗ₜ[A] e)

@[simp] theorem extendCoevaluation_tmul (m : M) (n : N) :
    extendCoevaluation A B M N (m ⊗ₜ[A] n) =
      ((1 : B) ⊗ₜ[A] m) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] n) :=
  tensorCompare_symm_tmul A B M N 1 m n

@[simp] theorem pairing_extendCoevaluation (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N) :
    extendPairing A B M N f (extendCoevaluation A B M N e) = algebraMap A B (f e) := by
  simp only [extendPairing, extendCoevaluation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, GLCAmitsurHom.extend_tmul, AlgebraTensorModule.rid_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- Base change commutes with the endomorphism defined by contraction. -/
theorem contract_extend (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N) :
    contract B E[M] E[N] (extendPairing A B M N f) (extendCoevaluation A B M N e) =
      GLCAmitsurHom.extend A B M M (contract A M N f e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp [extendCoevaluation, GLCAmitsurHom.extend]
  | tmul m n =>
    apply AlgebraTensorModule.ext
    intro b x
    rw [extendCoevaluation_tmul, contract_tmul, extendPairing_tmul,
      GLCAmitsurHom.extend_tmul, contract_tmul, mul_one, ← TensorProduct.smul_tmul]
    rw [TensorProduct.smul_tmul']
    change ((b * algebraMap A B (f (x ⊗ₜ[A] n))) * 1) ⊗ₜ[A] m =
      ((f (x ⊗ₜ[A] n)) • b) ⊗ₜ[A] m
    rw [mul_one, Algebra.smul_def, mul_comm]
  | add e e' he he' =>
    simp only [extendCoevaluation, TensorProduct.tmul_add, map_add, GLCAmitsurHom.extend] at he he' ⊢
    rw [he, he']

/-- Faithful flatness reflects whether contraction is the identity. -/
theorem contract_eq_id_iff_extend [Module.FaithfullyFlat A B]
    (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N) :
    contract A M N f e = LinearMap.id ↔
      contract B E[M] E[N] (extendPairing A B M N f) (extendCoevaluation A B M N e) =
        LinearMap.id := by
  rw [contract_extend]
  have id_extend : GLCAmitsurHom.extend A B M M LinearMap.id = LinearMap.id :=
    AlgebraTensorModule.lTensor_id
  rw [← id_extend]
  exact (GLCAmitsurHom.extend_injective A B M M).eq_iff.symm

theorem finite_projective_of_extend_contract_eq_id [Module.FaithfullyFlat A B]
    (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N)
    (h : contract B E[M] E[N] (extendPairing A B M N f)
      (extendCoevaluation A B M N e) = LinearMap.id) :
    Module.Finite A M ∧ Module.Projective A M :=
  finite_projective_of_contract_eq_id A M N f e
    ((contract_eq_id_iff_extend A B M N f e).mpr h)

/-- The inverse image of 1 under a compatible perfect pairing is the
base change of the analogous coevaluation tensor downstairs. -/
theorem extend_descended_coevaluation [Module.FaithfullyFlat A B]
    (F : E[M] ⊗[B] E[N] →ₗ[B] B) (h : Compatible A B M N F)
    (hF : Function.Bijective F) :
    let f := LinearEquiv.ofBijective _ ((bijective_descendPairing_iff A B M N F h).mpr hF)
    extendCoevaluation A B M N (f.symm 1) = (LinearEquiv.ofBijective F hF).symm 1 := by
  let f := descendPairing A B M N F h
  let ef := LinearEquiv.ofBijective f ((bijective_descendPairing_iff A B M N F h).mpr hF)
  let e := ef.symm 1
  apply hF.injective
  calc
    F (extendCoevaluation A B M N e) =
        extendPairing A B M N f (extendCoevaluation A B M N e) :=
      LinearMap.congr_fun (extend_descendPairing A B M N F h).symm _
    _ = algebraMap A B (f e) := pairing_extendCoevaluation A B M N f e
    _ = 1 := by
      have hb : f e = 1 := ef.apply_symm_apply 1
      rw [hb, map_one]
    _ = F ((LinearEquiv.ofBijective F hF).symm 1) :=
      ((LinearEquiv.ofBijective F hF).apply_symm_apply 1).symm

/-- An identity contraction for the inverse image of 1 in a compatible
perfect pairing gives finite projectivity downstairs. -/
theorem finite_projective_of_perfect_pairing [Module.FaithfullyFlat A B]
    (F : E[M] ⊗[B] E[N] →ₗ[B] B) (h : Compatible A B M N F)
    (hF : Function.Bijective F)
    (hc : contract B E[M] E[N] F ((LinearEquiv.ofBijective F hF).symm 1) = LinearMap.id) :
    Module.Finite A M ∧ Module.Projective A M := by
  let f := descendPairing A B M N F h
  let ef := LinearEquiv.ofBijective f ((bijective_descendPairing_iff A B M N F h).mpr hF)
  apply finite_projective_of_extend_contract_eq_id A B M N f (ef.symm 1)
  change contract B E[M] E[N] (extendPairing A B M N (descendPairing A B M N F h))
    (extendCoevaluation A B M N (ef.symm 1)) = LinearMap.id
  rw [extend_descendPairing, extend_descended_coevaluation A B M N F h hF]
  exact hc


end
end GLCFaithfulContraction
