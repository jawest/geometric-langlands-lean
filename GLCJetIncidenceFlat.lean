import GLCJetIncidence
import Mathlib.RingTheory.Flat.Basic

/-! The square-zero generator stays nonzero over every nonzero flat algebra. -/
namespace GLCJet.Incidence
open Matrix DualNumber
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open TensorProduct
variable {k : Type u} [Field k]

theorem eps_ne : (ε : k[ε]) ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:k) = 0 from congrArg TrivSqZeroExt.snd h)

theorem eps_exact : Function.Exact (LinearMap.mul k[ε] k[ε] ε)
    (LinearMap.mul k[ε] k[ε] ε) := by
  intro x
  change ε * x = 0 ↔ ∃ y : k[ε], ε * y = x
  constructor
  · intro h
    have v := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_mul] at v
    have e : TrivSqZeroExt.fst x = 0 := by simpa using v
    refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.snd x),TrivSqZeroExt.ext ?_ ?_⟩
    · simp [e]
    · rw [DualNumber.snd_mul]
      simp
  · rintro ⟨y,rfl⟩
    rw [← mul_assoc,eps_mul_eps,zero_mul]

variable (B : Type v) [CommRing B] [Algebra k[ε] B]

/-- The exactness calculation, transported across the left tensor unitor. -/
theorem flat_kernel [Module.Flat k[ε] B] (x : B) :
    algebraMap k[ε] B ε * x = 0 ↔ ∃ y : B, algebraMap k[ε] B ε * y = x := by
  let f := LinearMap.mul k[ε] k[ε] ε
  let e := TensorProduct.lid k[ε] B
  have action (y : B) :
      e (f.rTensor B (1 ⊗ₜ[k[ε]] y)) = algebraMap k[ε] B ε * y := by
    rw [LinearMap.rTensor_tmul]
    change (ε * (1 : k[ε])) • y = _
    rw [mul_one,Algebra.smul_def]
  constructor
  · intro h
    have z : f.rTensor B (1 ⊗ₜ[k[ε]] x) = 0 :=
      e.injective ((action x).trans (h.trans (map_zero e).symm))
    obtain ⟨w,hw⟩ := (Module.Flat.rTensor_exact B (eps_exact (k := k)) _).mp z
    refine ⟨e w,?_⟩
    have u : (1 ⊗ₜ[k[ε]] e w) = w := e.symm_apply_apply w
    rw [← action,u,show f.rTensor B w = 1 ⊗ₜ[k[ε]] x from hw]
    exact one_smul k[ε] x
  · rintro ⟨y,rfl⟩
    rw [← mul_assoc,← map_mul,eps_mul_eps,map_zero,zero_mul]

theorem flat_ne [Module.Flat k[ε] B] [Nontrivial B] :
    algebraMap k[ε] B ε ≠ 0 := by
  intro h
  obtain ⟨y,hy⟩ := (flat_kernel (k := k) B 1).mp (by rw [h,zero_mul])
  rw [h,zero_mul] at hy
  exact zero_ne_one hy

theorem diagonal_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : (diagonal t).map f = diagonal (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem upper_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : (upper t).map f = upper (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem flat_control [Module.Flat k[ε] B] [Nontrivial B] :
    ¬splitIncident ((diagonal ε).map (algebraMap k[ε] B)) ∧
      hasLine ((upper ε).map (algebraMap k[ε] B)) := by
  rw [diagonal_map,upper_map]
  exact ⟨diagonal_obstruction _ (flat_ne B), upper_line _⟩

end
end GLCJet.Incidence
