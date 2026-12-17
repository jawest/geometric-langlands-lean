import GLCTorusPolynomial
import GLCTorusChangedLift
import Mathlib.Algebra.Polynomial.Degree.Support

/-! # Finite sums of arbitrary cocycles and the graded ring structure -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

variable [CharZero k]

/-- Every element has finite homogeneous support and admits actual cycle representatives. -/
theorem finite_cycles (a : Graded k) :
    ∃ (I : Finset ℕ) (z : ∀ i, Z k (2*i)), a = ∑ i ∈ I, homogeneous k (cl k (z i)) := by
  let f := presentation k a
  refine ⟨f.support,fun i => rep k ((scalar k i).symm (f.coeff i)),?_⟩
  apply (presentation k).injective
  rw [map_sum]
  refine f.as_sum_support.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [rep_cl, presentation_homogeneous, LinearEquiv.apply_symm_apply]

/-- The ring product is the bilinear extension of actual cycle multiplication.
This holds for any finite decompositions and choices of representatives. -/
theorem finite_product (I J : Finset ℕ) (x y : ∀ i, Z k (2*i)) :
    (∑ i ∈ I, homogeneous k (cl k (x i))) * (∑ j ∈ J, homogeneous k (cl k (y j))) =
    ∑ i ∈ I, ∑ j ∈ J, homogeneous k
      (regrade k (Nat.mul_add 2 i j).symm (cl k (cycleProduct k (x i) (y j)))) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => homogeneous_cocycles k _ _

theorem degree_zero_rep : diagonalRep k (fundamental k 0) = 1 := by
  rw [diagonal_formula, fundamental, classOf, LinearEquiv.apply_symm_apply, GLCTorusAtlas.coeff,
    GLCTorusAtlas.volume_basis, one_smul]
  change fixed k (ExteriorAlgebra.ιMulti k 0 (Pi.basisFun k (Fin 0))) = 1
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

theorem changed_polynomial :
    presentation k (homogeneous k (n := 2) (cl k (cycleProduct k (changedLift k) (generatorLift k)))) =
      Polynomial.X ^ 2 := by
  have e : cl k (generatorLift k) = fundamental k 1 := lifted_class k _
  have h : homogeneous k (n := 1) (cl k (changedLift k)) * homogeneous k (n := 1) (cl k (generatorLift k)) =
      homogeneous k (n := 2) (cl k (cycleProduct k (changedLift k) (generatorLift k))) :=
    homogeneous_cocycles k (m := 1) (n := 1) (changedLift k) (generatorLift k)
  rw [← h, changed_class, e, map_mul, generator, pow_two]

end
end GLCTorusAW
