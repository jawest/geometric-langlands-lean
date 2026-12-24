import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Data.Matrix.Notation

/-!
# The first exterior derivative of relative Kähler forms

Descend the additive rule a db ↦ da ∧ db through the actual presentation
of Ω[A/k]. Only degrees zero, one and two are used.
-/

open KaehlerDifferential
namespace GLCCurveExterior
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

section Wedge
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem wedge_coe (R : Type*) [CommRing R] [Module R M] (x y : M) :
    (exteriorPower.ιMulti R 2 ![x,y]).val =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

/-- The alternating product in the actual second exterior power. -/
def wedge (R : Type*) [CommRing R] [Module R M] : M →ₗ[R] M →ₗ[R] (⋀[R]^2 M) :=
  LinearMap.mk₂ R (fun x y => exteriorPower.ιMulti R 2 ![x,y])
    (fun x y z => by apply Subtype.ext; simp only [Submodule.coe_add, wedge_coe, map_add, add_mul])
    (fun a x y => by apply Subtype.ext; simp only [SetLike.val_smul, wedge_coe, map_smul,
      smul_mul_assoc])
    (fun x y z => by apply Subtype.ext; simp only [Submodule.coe_add, wedge_coe, map_add, mul_add])
    (fun a x y => by apply Subtype.ext; simp only [SetLike.val_smul, wedge_coe, map_smul,
      mul_smul_comm])

theorem wedge_swap (x y : M) : wedge R x y + wedge R y x = 0 := by
  apply Subtype.ext
  change (exteriorPower.ιMulti R 2 ![x,y]).val + (exteriorPower.ιMulti R 2 ![y,x]).val = 0
  rw [wedge_coe, wedge_coe, ExteriorAlgebra.ι_add_mul_swap]

end Wedge

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
local notation "d" => D k A
local notation "T" => Finsupp.linearCombination A (D k A)
local notation "Two" => (⋀[A]^2 (Ω[A⁄k]))

/-- Differentiate the coefficients of a formal linear combination of exact forms. -/
def raw : (A →₀ A) →+ Two :=
  Finsupp.liftAddHom fun b =>
    (wedge A |>.flip (d b)).toAddMonoidHom.comp (d).toLinearMap.toAddMonoidHom

theorem raw_single (b a : A) :
    raw k A (Finsupp.single b a) = wedge A (d a) (d b) := by
  rw [raw, Finsupp.liftAddHom_apply_single]
  rfl

theorem raw_smul (a : A) (x : A →₀ A) :
    raw k A (a • x) = wedge A (d a) (T x) + a • raw k A x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, map_add, map_add, smul_add, add_add_add_comm]
  | single b c =>
    rw [Finsupp.smul_single, raw_single, smul_eq_mul, Derivation.leibniz, map_add,
      LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Finsupp.linearCombination_single, map_smul, raw_single, add_comm]

/-- On the submodule of relations the extra Leibniz term vanishes. -/
theorem raw_rel {x : A →₀ A} (hx : T x = 0) : raw k A x = 0 := by
  rw [← LinearMap.mem_ker, kerTotal_eq, kerTotal] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨a,b⟩,rfl⟩ | ⟨⟨a,b⟩,rfl⟩) | ⟨a,rfl⟩) <;>
      simp [raw_single, Derivation.map_one_eq_zero, wedge_swap]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x hx ih =>
    have h : T x = 0 := by rw [← LinearMap.mem_ker, kerTotal_eq]; exact hx
    rw [raw_smul, h, map_zero, ih, smul_zero, zero_add]

def dOne : Ω[A⁄k] →+ Two :=
  AddMonoidHom.liftOfRightInverse (T).toAddMonoidHom (Function.surjInv
    (linearCombination_surjective k A)) (Function.surjInv_eq (linearCombination_surjective k A))
    ⟨raw k A, fun _ hx => raw_rel k A hx⟩

theorem dOne_total (x : A →₀ A) : dOne k A (T x) = raw k A x :=
  AddMonoidHom.liftOfRightInverse_comp_apply (T).toAddMonoidHom _ _
    ⟨raw k A, fun _ hx => raw_rel k A hx⟩ x

theorem dOne_D (a : A) : dOne k A (d a) = 0 := by
  simpa only [Finsupp.linearCombination_single, one_smul, raw_single,
    Derivation.map_one_eq_zero, map_zero, LinearMap.zero_apply] using
    dOne_total k A (Finsupp.single a 1)

theorem dOne_smul (a : A) (x : Ω[A⁄k]) :
    dOne k A (a • x) = wedge A (d a) x + a • dOne k A x := by
  obtain ⟨x,rfl⟩ := linearCombination_surjective k A x
  rw [← map_smul, dOne_total, dOne_total, raw_smul]

end
end GLCCurveExterior
