import GLCProjectiveRigidSquare

/-! Restriction and derivative squares for the pullback, including the negative infinity frame. The forms difference detects both chart components. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)
open Cartier Forms
open LaurentPolynomial (T)
local notation "L₀" => LaurentPolynomial k

def pair : Pairs k →ₗ[k] Pairs k :=
  (function k Side.zero).prodMap (function k Side.infinity)

def forms : Pairs k →ₗ[k] Pairs k :=
  (form k Side.zero).prodMap (form k Side.infinity)

def middle : Middle k →ₗ[k] Middle k := (laurent k).prodMap (forms k)

theorem pull_zero (s : Pairs k) : atZero k (pair k s) = atZero k s := origin k s.1

theorem functions_square (s : Pairs k) : δ₀ (pair k s) = laurent k (δ₀ s) := by
  apply (overlapCoordinate k).injective
  rw [laurent_read, section_functions, section_functions]
  simp only [pair, LinearMap.prodMap_apply, function_read, expand_chart, map_sub]

theorem forms_square (s : Pairs k) : δ₁ (forms k s) = logForm k (δ₁ s) := by
  apply (readLog k).injective
  rw [log_read, section_forms, section_forms]
  simp only [forms, LinearMap.prodMap_apply, form_read, smul_mul_assoc, inverseForm_X,
    map_smul, expand_chart, map_sub, smul_sub]

theorem chart_square (s : Pairs k) : chartD k (pair k s) = forms k (chartD k s) := by
  apply forms_injective k
  rw [DeRham.square, functions_square, overlap_square, forms_square, DeRham.square]

theorem first_square (s : Pairs k) : dZero k (pair k s) = middle k (dZero k s) :=
  Prod.ext (functions_square k s) (chart_square k s)

theorem second_square (s : Middle k) : dOne k (middle k s) = logForm k (dOne k s) := by
  rw [dOne_apply, dOne_apply, show (middle k s).2 = forms k s.2 from rfl,
    show (middle k s).1 = laurent k s.1 from rfl, forms_square, overlap_square, map_sub]

def squareMap : total k ⟶ total k where
  τ₁ := ModuleCat.ofHom (pair k)
  τ₂ := ModuleCat.ofHom (middle k)
  τ₃ := ModuleCat.ofHom (logForm k)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (first_square k)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (second_square k)

theorem square_eval : squareMap k ≫ evaluation k = evaluation k := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (pull_zero k)
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_tgt _ _

def squareBased : based k ⟶ based k :=
  (kernelLimit k).lift (KernelFork.ofι (forgetFrame k ≫ squareMap k)
    (show (forgetFrame k ≫ squareMap k) ≫ evaluation k = 0 by
      rw [Category.assoc, square_eval, evaluation_zero]))

theorem square_forget : squareBased k ≫ forgetFrame k = forgetFrame k ≫ squareMap k :=
  (kernelLimit k).fac _ WalkingParallelPair.zero

end
end GLC1.ProjectiveLine.Rigid
