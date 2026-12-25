import Mathlib.RingTheory.Etale.Kaehler

open TensorProduct KaehlerDifferential
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 560

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
variable [Algebra.FormallyEtale A B]

/-- Extend any base derivation with values in the chart ring, not
just in an ordinary principal localization. -/
def extendEtaleDerivation (d : Derivation k A B) : Derivation k B B :=
  ((d.liftKaehlerDifferential.liftBaseChange B).comp
    (tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap).compDer (D k B)

theorem extendEtaleDerivation_apply (d : Derivation k A B) (a : A) :
    extendEtaleDerivation d (algebraMap A B a) = d a := by
  simp [extendEtaleDerivation,tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem etaleDerivation_ext {d e : Derivation k B B}
    (h : ∀ a : A, d (algebraMap A B a) = e (algebraMap A B a)) : d = e := by
  let E := tensorKaehlerEquivOfFormallyEtale k A B
  let l := d.liftKaehlerDifferential
  let r := e.liftKaehlerDifferential
  let T : Ω[A⁄k] →ₗ[A] B :=
    (l.comp E.toLinearMap).restrictScalars A ∘ₗ TensorProduct.mk A B (Ω[A⁄k]) 1
  let T' : Ω[A⁄k] →ₗ[A] B :=
    (r.comp E.toLinearMap).restrictScalars A ∘ₗ TensorProduct.mk A B (Ω[A⁄k]) 1
  have eq : T = T' := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change l (E ((1:B) ⊗ₜ[A] D k A a)) = r (E ((1:B) ⊗ₜ[A] D k A a))
    have he : E ((1:B) ⊗ₜ[A] D k A a) = D k B (algebraMap A B a) :=
      (E.symm_apply_eq.mp (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k A B a)).symm
    rw [he]
    exact (Derivation.liftKaehlerDifferential_comp_D d _).trans
      ((h a).trans (Derivation.liftKaehlerDifferential_comp_D e _).symm)
  have full (z : B ⊗[A] Ω[A⁄k]) : l (E z) = r (E z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero,map_zero]
    | tmul b a =>
      have hx := LinearMap.congr_fun eq a
      change l (E ((1:B) ⊗ₜ[A] a)) = r (E ((1:B) ⊗ₜ[A] a)) at hx
      have hb : b ⊗ₜ[A] a = b • ((1:B) ⊗ₜ[A] a) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hb, map_smul, hx]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  ext b
  have z := full (E.symm (D k B b))
  rw [LinearEquiv.apply_symm_apply] at z
  simpa only [l,r,Derivation.liftKaehlerDifferential_comp_D] using z

theorem extendEtaleDerivation_unique (d : Derivation k A B) (e : Derivation k B B)
    (h : ∀ a : A, e (algebraMap A B a) = d a) : e = extendEtaleDerivation d :=
  etaleDerivation_ext (fun a => (h a).trans (extendEtaleDerivation_apply d a).symm)

end
end GLCJet.EtaleTensor
