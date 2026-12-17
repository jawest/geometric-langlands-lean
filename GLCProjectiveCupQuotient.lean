import GLCProjectiveCupCycles

/-! Cohomology as the direct sum of cycles modulo boundaries, with its induced product and explicit degree-two generator. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "H" => TrivSqZeroExt k k

def boundary : Cochains k →ₗ[k] Cycles k :=
  (d k).codRestrict _ fun x => LinearMap.mem_ker.mpr (d_squared k x)

abbrev Cohomology := (Cycles k) ⧸ LinearMap.range (boundary k)

def invariant : Cohomology k →ₗ[k] H :=
  (LinearMap.range (boundary k)).liftQ ((coeff k).comp (Cycles k).subtype) (by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (coeff_d k x))

def classify : Cohomology k ≃ₗ[k] H := by
  apply LinearEquiv.ofBijective (invariant k)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    intro hx
    change coeff k x.val = 0 at hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨lower k x.val, Subtype.ext ?_⟩
    have h := normalize k x
    rw [hx, map_zero, add_zero] at h
    exact h.symm
  · exact fun a => ⟨Submodule.Quotient.mk (represent k a), coeff_include k a⟩

theorem classify_mk (x : Cycles k) :
    classify k (Submodule.Quotient.mk x) = coeff k x.val := rfl

def times : Cohomology k →ₗ[k] Cohomology k →ₗ[k] Cohomology k :=
  ((LinearMap.mul k H).compl₁₂ (classify k).toLinearMap (classify k).toLinearMap).compr₂
    (classify k).symm.toLinearMap

theorem classify_times (a b : Cohomology k) :
    classify k (times k a b) = classify k a * classify k b :=
  (classify k).apply_symm_apply _

theorem times_mk (x y : Cycles k) :
    times k (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (multiplyCycles k x y) := by
  apply (classify k).injective
  rw [classify_times, classify_mk, classify_mk, classify_mk, coeff_product]

def constant (a : k) : Cohomology k :=
  Submodule.Quotient.mk (represent k (TrivSqZeroExt.inl a))

def generator : Cohomology k :=
  Submodule.Quotient.mk (represent k (TrivSqZeroExt.inr (1 : k)))

theorem generator_read : classify k (generator k) = TrivSqZeroExt.inr (1 : k) :=
  coeff_include k _

theorem generator_form :
    (represent k (TrivSqZeroExt.inr (1 : k))).val = (0, 0, dlog k) := by
  exact Prod.ext (map_zero (diagonal k)) (Prod.ext rfl
    ((Rigid.pole_apply k 1).trans (one_smul k _)))

theorem generator_ne : generator k ≠ 0 := by
  intro h
  have e := generator_read k
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg TrivSqZeroExt.snd e : (0 : k) = 1)

theorem generator_square : times k (generator k) (generator k) = 0 := by
  apply (classify k).injective
  rw [classify_times, generator_read, TrivSqZeroExt.inr_mul_inr, map_zero]

theorem constant_mul (a : k) (b : Cohomology k) :
    times k (constant k a) b = a • b := by
  apply (classify k).injective
  have h : classify k (constant k a) = algebraMap k H a :=
    coeff_include k (TrivSqZeroExt.inl a)
  rw [classify_times, h, map_smul, Algebra.smul_def]

end
end GLC1.ProjectiveLine.Cup
