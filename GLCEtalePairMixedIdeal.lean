import GLCEtaleTensorSecond
import Mathlib.RingTheory.Kaehler.Basic

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

def pairOriginalToMixed : A ⊗[k] A →ₐ[k] B ⊗[k] A :=
  Algebra.TensorProduct.map ((Algebra.ofId A B).restrictScalars k) (AlgHom.id k A)

def mixedFold : B ⊗[k] A →ₐ[k] B :=
  Algebra.TensorProduct.lift (AlgHom.id k B) ((Algebra.ofId A B).restrictScalars k)
    (fun _ _ => Commute.all _ _)

theorem mixedFold_tmul (b : B) (a : A) :
    mixedFold k A B (b ⊗ₜ[k] a) = b * algebraMap A B a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem mixedFold_replaceSecond :
    mixedFold k A B =
      (Algebra.TensorProduct.lmul' (S := B) k).comp (replaceSecond k A B B) := by
  apply Algebra.TensorProduct.ext'
  intro b a
  rw [mixedFold_tmul, AlgHom.comp_apply, replaceSecond_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

def mixedExtendedIdeal : Ideal (B ⊗[k] A) :=
  (KaehlerDifferential.ideal k A).map (pairOriginalToMixed k A B).toRingHom

theorem mixed_quotient_endpoints (a : A) :
    Ideal.Quotient.mk (mixedExtendedIdeal k A B) ((1 : B) ⊗ₜ[k] a) =
      Ideal.Quotient.mk (mixedExtendedIdeal k A B) ((algebraMap A B a) ⊗ₜ[k] (1 : A)) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  have h := Ideal.mem_map_of_mem (pairOriginalToMixed k A B).toRingHom
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a)
  change pairOriginalToMixed k A B ((1:A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)) ∈
    mixedExtendedIdeal k A B at h
  simpa only [map_sub, pairOriginalToMixed, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.restrictScalars_apply, Algebra.ofId_apply, map_one] using h

theorem mixed_quotient_factors : Ideal.Quotient.mkₐ k (mixedExtendedIdeal k A B) =
    ((Ideal.Quotient.mkₐ k (mixedExtendedIdeal k A B)).comp
      Algebra.TensorProduct.includeLeft).comp (mixedFold k A B) := by
  apply Algebra.TensorProduct.ext'
  intro b a
  let q := Ideal.Quotient.mkₐ k (mixedExtendedIdeal k A B)
  change q (b ⊗ₜ[k] a) = q ((mixedFold k A B (b ⊗ₜ[k] a)) ⊗ₜ[k] (1:A))
  rw [mixedFold_tmul]
  calc
    _ = q ((b ⊗ₜ[k] (1:A)) * ((1:B) ⊗ₜ[k] a)) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = q ((b ⊗ₜ[k] (1:A)) * ((algebraMap A B a) ⊗ₜ[k] (1:A))) := by
      rw [map_mul,map_mul]
      exact congrArg _ (mixed_quotient_endpoints k A B a)
    _ = _ := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem mixedFold_original : (mixedFold k A B).comp (pairOriginalToMixed k A B) =
    ((Algebra.ofId A B).restrictScalars k).comp (Algebra.TensorProduct.lmul' (S := A) k) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [AlgHom.comp_apply, pairOriginalToMixed, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply, mixedFold_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, map_mul]

/-- The mixed diagonal is the extension of the old diagonal ideal, not
a kernel identified by assuming flat base change. -/
theorem mixedExtendedIdeal_eq_kernel :
    mixedExtendedIdeal k A B = RingHom.ker (mixedFold k A B).toRingHom := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change mixedFold k A B (pairOriginalToMixed k A B z) = 0
    have e := DFunLike.congr_fun (mixedFold_original k A B) z
    change mixedFold k A B (pairOriginalToMixed k A B z) =
      algebraMap A B (Algebra.TensorProduct.lmul' (S := A) k z) at e
    change Algebra.TensorProduct.lmul' (S := A) k z = 0 at hz
    rw [e,hz,map_zero]
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e := DFunLike.congr_fun (mixed_quotient_factors k A B) z
    change mixedFold k A B z = 0 at hz
    change Ideal.Quotient.mk _ z =
      Ideal.Quotient.mk (mixedExtendedIdeal k A B) (mixedFold k A B z ⊗ₜ[k] (1:A)) at e
    rw [e,hz, TensorProduct.zero_tmul,map_zero]

end
end GLCJet.EtaleTensor
