import GLCJetLawBase

/-! Maps on endpoint tensors. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

variable {R B S M N : Type} [CommRing R] [CommRing B] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (p : R →+* B)

theorem pull_induct (P : Pull p M → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hg : ∀ c : B, ∀ x : M, P (c • gen p x))
    (z : Pull p M) : P z := by
  letI := p.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | tmul c x =>
    have h := hg c x
    rwa [gen,smul_tmul',smul_eq_mul,mul_one] at h

theorem send_scalar (g : B →+* S) (q : R →+* S) (h : ∀ r, g (p r) = q r)
    (c : B) (x : Pull p M) :
    send g (p := p) (p' := q) h (c • x) = g c • send g (p := p) (p' := q) h x := by
  letI := g.toAlgebra
  unfold send
  rw [← smul_tmul,Algebra.smul_def,mul_one]
  change cancel g M h ((g c) ⊗ₜ[B] x) = _
  rw [← map_smul,smul_tmul',smul_eq_mul,mul_one]

def liftMap (f : M →ₗ[R] N) : Pull p M →ₗ[B] Pull p N :=
  letI := p.toAlgebra
  f.baseChange B

theorem lift_gen (f : M →ₗ[R] N) (x : M) : liftMap p f (gen p x) = gen p (f x) := rfl

theorem gen_scalar (r : R) (x : M) : gen p (r • x) = p r • gen p x := by
  letI := p.toAlgebra
  rw [gen,gen,← smul_tmul,Algebra.smul_def,mul_one,smul_tmul',smul_eq_mul,mul_one]
  rfl

end
end GLCJet.Reverse
