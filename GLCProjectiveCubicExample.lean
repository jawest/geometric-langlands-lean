import GLCProjectiveCubicClassify
import GLCProjectiveCubicMixed

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Specialization to k[ε]/(ε³) and a rational comparison on the actual
glued lines. All reduction tests are pullbacks of chart morphisms. -/

variable (k : Type u) [Field k]

theorem cubic {t : (LaurentPolynomial (Base k))ˣ} {w : (Base k)[X] × (Base k)[X]}
    (small : Small (ideal k) (t.val - 1)) (h : Compatible t w) :
    ∃! p : (glued (line t) ≅ glued (line 1)) × (glued (form t) ≅ glued (form 1)),
      Horizontal k h trivial p.1 p.2 ∧ Preserves (ideal k) p.1 ∧ Preserves (ideal k) p.2 ∧
      read p.1 = read p.2 ∧ origin (read p.1 Side.zero) = 1 := by
  obtain ⟨f,g,hf,h₁,h₂,h₃,h₄⟩ := rigidity k (nil k) small h
  refine ⟨(f,g),⟨hf,h₁,h₂,h₃,h₄⟩,?_⟩
  rintro ⟨a,b⟩ ⟨_,_,_,e,i⟩
  change read a = read b at e
  change origin (read a Side.zero) = 1 at i
  exact Prod.ext (framed_unique a f (i.trans h₄.symm))
    (framed_unique b g (by rw [← e,← h₃,i,h₄]))

def rationalLine := onLine (show crossing = product multiplier⁻¹ multiplier from rfl)
def rationalForms := onForms (show crossing = product multiplier⁻¹ multiplier from rfl)

theorem rational :
    crossing ≠ 1 ∧ q.coeff 1 = -(eps ℚ ^ 2) ∧ q.coeff 1 ≠ 0 ∧
    Horizontal ℚ connection trivial rationalLine rationalForms ∧
    Preserves (ideal ℚ) rationalLine ∧ Preserves (ideal ℚ) rationalForms ∧
    (∀ i, read rationalLine i = multiplier) ∧ origin (read rationalLine Side.zero) = 1 := by
  have e : crossing = product multiplier⁻¹ multiplier := rfl
  have a : read rationalLine = factors multiplier multiplier := read_iso (line_square e)
  have b : read rationalForms = factors multiplier multiplier := read_iso (form_square e)
  have g (i : Side.{0}) : factors multiplier multiplier i = multiplier := by cases i <;> rfl
  refine ⟨crossing_ne_one, quadratic.1, quadratic.2, horizontal ℚ connection e, ?_, ?_, ?_, ?_⟩
  · rw [preserves_iff,a]
    exact fun i => by rw [g]; exact reduces
  · rw [preserves_iff,b]
    exact fun i => by rw [g]; exact reduces
  · rw [a]
    exact g
  · rw [a,g,at_zero]

end
end GLC1.ProjectiveLine.Cubic
