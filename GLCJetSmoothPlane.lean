import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Smoothness of the polynomial chart from one variable and no relations. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
open AlgebraicGeometry
variable (R : Type u) [CommRing R]

/-- The evaluation defining the single-generator presentation is an isomorphism. -/
theorem free_coordinate :
    Function.Bijective (MvPolynomial.aeval (R := R) (fun _ : Unit => (Polynomial.X : Polynomial R))) :=
  (MvPolynomial.pUnitAlgEquiv R).bijective

/-- Empty relations give the unit Jacobian. -/
theorem polynomial_standard :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (Polynomial.C : R →+* Polynomial R) := by
  let Q : Algebra.PreSubmersivePresentation.{0,0} R (Polynomial R) :=
    { toGenerators := Algebra.Generators.ofSurjective (fun _ : Unit => Polynomial.X)
        (free_coordinate R).2
      rels := Empty
      relation := Empty.elim
      span_range_relation_eq_ker := by
        rw [Set.range_eq_empty,Ideal.span_empty]
        symm
        rw [← RingHom.injective_iff_ker_eq_bot]
        exact (free_coordinate R).1
      map := Empty.elim
      map_inj := by intro a; exact Empty.elim a
      relations_finite := inferInstanceAs (Finite Empty) }
  haveI : IsEmpty Q.rels := inferInstanceAs (IsEmpty Empty)
  have h : IsUnit Q.jacobian := by
    classical
    rw [Q.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
    exact isUnit_one
  let B : Algebra.SubmersivePresentation.{0,0} R (Polynomial R) :=
    { toPreSubmersivePresentation := Q
      jacobian_isUnit := h
      isFinite := ⟨inferInstanceAs (Finite Unit), inferInstanceAs (Finite Empty)⟩ }
  have e : (algebraMap R (Polynomial R)).toAlgebra = (inferInstance : Algebra R (Polynomial R)) := by
    ext
    rw [Algebra.smul_def]
    rfl
  change RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap R (Polynomial R))
  rw [RingHom.IsStandardSmoothOfRelativeDimension,e]
  exact ⟨⟨B,by change Nat.card Unit - Nat.card Empty = 1; simp⟩⟩

theorem plane_smooth :
    IsSmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom ((Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)).comp
        (Polynomial.C : R →+* Polynomial R)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @IsSmoothOfRelativeDimension 2)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (RingHom.IsStandardSmoothOfRelativeDimension.comp (polynomial_standard (Polynomial R))
      (polynomial_standard R))

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
